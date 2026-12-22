def run(g,pairs):
  def rec(pairs,words):
    if not pairs:
        yield words;return
    for t in pairs:
        for i in [*{w for w in words if w[-1]==t[0]},t[0]]:
            for j in [*{w for w in words if w[0]==t[1]},t[1]]:
                if i+j in words:continue
                yield from rec(pairs-{t},tuple(sorted(words+(i+j,))))
  return set(rec(set(pairs),()))
