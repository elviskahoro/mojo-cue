from cue import eval_source, to_cue, validate


def main() raises:
    var sample = String(
        'a: 1 & int\nb: "x" | *"y"\n#Def: { c?: [1, 2.5] }\n',
    )
    var v = eval_source(sample)
    print(to_cue(v))
    var errs = validate(v)
    if len(errs) > 0:
        print("validation:")
        for e in errs:
            print("  ", e)