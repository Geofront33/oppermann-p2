#!/usr/bin/env python3
"""Price all tail offsets using only previously checked states and their quote caps."""

from collections import defaultdict
from struct import Struct, iter_unpack

import scout_quadratic_affine_paths as affine


def old_observations():
    archive = affine.ORDINARY
    narrow = [word for word,_ in iter_unpack('<QI',(archive/'tail-1.bin').read_bytes())]
    wide = [word for word,_ in iter_unpack('<QI',(archive/'tail-4.bin').read_bytes())]
    guard = 29108*25000
    observations, start = [], 0
    recorded = iter_unpack('<HHH',(archive/'common-tail-runs.bin').read_bytes())
    for run,(stop,stage,offset) in enumerate(recorded):
        for i in range(start,stop):
            unit = narrow[i]+guard if i < len(narrow) else -1
            large = wide[i-131]+guard if 131 <= i < 131+len(wide) else -1
            observations.append((stage,10435+i+offset,offset,unit,large,run,i))
        start = stop
    return sorted(observations)


def reused_tail_source(code):
    entries = ''.join('  {'+','.join(map(str,row[:5]))+'},\n' for row in old_observations())
    code = affine.substitute(code,'std::vector<OfferLine> previousOffers(S+1);','''
struct ArchivedObservation { int stage, address, offset; i64 unit, wide; };
const std::vector<ArchivedObservation> observed = {
'''+entries+'''};
size_t archivePosition = 0;
std::vector<std::vector<OfferLine>> archivedHulls(S+1);
std::vector<OfferLine> previousOffers(S+1);''')
    code = affine.substitute(code,'''void recordOffer(int address, OfferLine next) {
  auto &hull = offerHulls.at(address);''','''void recordOffer(int address, OfferLine next,
                 std::vector<std::vector<OfferLine>> &bank = offerHulls) {
  auto &hull = bank.at(address);''')
    code = affine.substitute(code,'  for (int t = level; t <= S; ++t) {','''
  if (stage == 0)
    for (int t = 0; t <= S; ++t)
      recordOffer(t,{hard[t],marked[t],stage},archivedHulls);
  while (archivePosition < observed.size() && observed[archivePosition].stage == stage) {
    const auto &obs = observed[archivePosition++];
    const i64 h = hard.at(obs.address);
    i128 cap = INT64_MAX;
    if (obs.unit >= 0) cap = i128(obs.unit) - i128(h)*(1+obs.offset);
    if (obs.wide >= 0) cap = std::min(cap,i128(obs.wide)-i128(h)*(4+obs.offset));
    if (cap < marked.at(obs.address)) throw std::logic_error("archive does not dominate stock state");
    recordOffer(obs.address,{h,word(cap),stage},archivedHulls);
  }
  for (int t = level; t <= S; ++t) {''')
    return affine.substitute(code,'void finishAffine(std::vector<Row> &rows) {','''
void finishAffine(std::vector<Row> &rows) {
  if (archivePosition != observed.size()) throw std::logic_error("incomplete archive");
  offerHulls.swap(archivedHulls);''')


def source_indices(tape):
    """Locate the old route and old query index for each shared tail line."""
    start, stop = Struct('<HH').unpack_from(tape)
    lines = list(iter_unpack('<HHqq',tape[4:]))
    if stop-start != len(lines):
        raise ValueError('incomplete common tail')
    archives = defaultdict(list)
    for stage,address,offset,unit,wide,run,i in old_observations():
        archives[stage,address].append((run,i,offset,unit,wide))
    initial = (affine.NATIVE_INPUTS/'lean-hard.bin').read_bytes()
    word = Struct('<q')
    count = len(initial)//(2*word.size)
    indices = bytearray()
    seed_count = 0
    for t,(stage,offset,hard,mark) in enumerate(lines,start):
        s = t+offset
        if stage == 0:
            seed_count += 1
            hard_word, = word.unpack_from(initial,s*word.size)
            residual = 33137-s
            residual_word, = word.unpack_from(initial,(s+(count if residual < 0 else 0))*word.size)
            if hard != hard_word or mark < residual*residual_word:
                raise ValueError(f'invalid seed at query {t}')
            indices.extend(Struct('<HH').pack(65535,0))
            continue
        for run,i,old_offset,unit,wide in archives[stage,s]:
            caps = [bound-(span+old_offset)*hard for span,bound in ((1,unit),(4,wide)) if bound >= 0]
            if min(caps) <= mark:
                indices.extend(Struct('<HH').pack(run,i))
                break
        else:
            raise ValueError(f'no old tail source for query {t}')
    return indices, seed_count


if __name__ == '__main__':
    affine.CPP = reused_tail_source(affine.CPP)
    affine.main()
