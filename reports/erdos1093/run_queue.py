"""Run def4_numba.py for k in the given order, at most W processes at once; each k writes runs/def4_k<k>.txt.
After each k finishes, its pairs are re-checked with verify_pairs.py into runs/verify_k<k>.txt."""
import subprocess, sys, pathlib, time
here = pathlib.Path(__file__).resolve().parent
runs = here / "runs"; runs.mkdir(exist_ok=True)
W = int(sys.argv[1]); ks = [int(x) for x in sys.argv[2:]]
todo = list(ks); live = {}
log = open(runs / "queue.log", "a", encoding="utf-8")
def say(s):
    log.write(time.strftime("%H:%M:%S ") + s + "\n"); log.flush()
while todo or live:
    while todo and len(live) < W:
        k = todo.pop(0)
        f = open(runs / f"def4_k{k}.txt", "w", encoding="utf-8")
        live[k] = (subprocess.Popen([sys.executable, str(here / "def4_numba.py"), str(k)], stdout=f, stderr=subprocess.STDOUT), f, time.time())
        say(f"start k={k}")
    time.sleep(5)
    for k in list(live):
        p, f, t0 = live[k]
        if p.poll() is not None:
            f.close(); del live[k]
            out = (runs / f"def4_k{k}.txt").read_text(encoding="utf-8")
            pairs = [l for l in out.splitlines() if l and l.split()[0] == str(k)]
            v = subprocess.run([sys.executable, str(here / "verify_pairs.py")], input="\n".join(pairs) + "\n",
                               capture_output=True, text=True)
            (runs / f"verify_k{k}.txt").write_text(v.stdout + v.stderr, encoding="utf-8")
            done = [l for l in out.splitlines() if l.startswith("DONE")]
            say(f"end k={k} rc={p.returncode} {time.time()-t0:.0f}s pairs={len(pairs)} {done[-1] if done else 'NO DONE LINE'}")
say("queue finished")
