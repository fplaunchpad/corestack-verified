"""Labels by limits, by votes, by steps and by the nearest centre: a plain program for the
words of experiments/coverage/images/rule_4.md.

Every number is a whole number. `None` is the mark for missing. `Refused` is raised where the
rule refuses a question, with the name of the refusal. `answer` takes a question as a
dictionary, which README.md describes, and gives its answer as one.
"""

FIGURE = 10**12
GAPS = ('no', 'skip', 'sure', 'all')


class Refused(Exception):
    pass


def refuse_if(bad, name):
    if bad:
        raise Refused(name)


def one_of(word, words):
    """A word that is no choice makes no question of the rule, so it is no refusal."""
    if word not in words:
        raise ValueError(f'{word!r} is none of {words}')


def outside(v, low, high):
    return not low <= v <= high


def figure_outside(v):
    return v is not None and outside(v, -FIGURE, FIGURE)


def label_outside(v):
    return v is not None and outside(v, 0, 255)


# ------------------------------------------------ section 2: a vote from a figure

def vote_of(v, *ranges):
    if v is None:
        return None
    return int(any(low <= v <= high for low, high in ranges))


def vote(v, ranges):
    """`ranges` are pairs (from, to)."""
    refuse_if(outside(len(ranges), 1, 20), 'Size')
    refuse_if(any(figure_outside(low) or figure_outside(high) or low > high for low, high in ranges), 'Range')
    refuse_if(figure_outside(v), 'Value')
    return {'vote': vote_of(v, *ranges)}


# ------------------------------------------------ section 3: votes counted

def not_a_vote(v):
    return v not in (0, 1, None)


def count(votes, needs, gap):
    """`needs` has the need for c votes at place c, counted from 1."""
    yes, no, missing = votes.count(1), votes.count(0), votes.count(None)
    counted = yes + no if gap == 'skip' else len(votes)
    need = needs[counted - 1] if counted else None
    if not counted:
        result, reason = None, 2 if votes else 1
    elif gap == 'all' and missing:
        result, reason = None, 3
    elif gap == 'sure' and yes < need <= yes + missing:
        result, reason = None, 4
    else:
        result, reason = int(yes >= need), 0
    return {'answer': result, 'reason': reason, 'yes': yes, 'no': no, 'missing': missing, 'need': need}


def votes_counted(votes, needs, gap):
    one_of(gap, GAPS)
    refuse_if(len(votes) > 100 or len(needs) != len(votes), 'Size')
    refuse_if(any(outside(need, 1, 100) for need in needs), 'Need')
    refuse_if(any(not_a_vote(v) for v in votes), 'Vote')
    return count(votes, needs, gap)


# ------------------------------------------------ section 4: a label by steps

TESTS = {'below': lambda v, limit: v < limit, 'most': lambda v, limit: v <= limit, 'above': lambda v, limit: v > limit,
         'least': lambda v, limit: v >= limit, 'equal': lambda v, limit: v == limit}


def by_steps(start, figures, steps):
    """The label, the number of the last step that changed it, and the state and distance of each."""
    label, last, states, distances = start, 0, [], []
    for number, (among, place, test, limit, to, gap) in enumerate(steps, 1):
        v = figures[place - 1]
        if label is None:
            state = 5
        elif label not in among:
            state = 0
        elif v is None:
            state = 3 if gap == 'stay' else 4
        else:
            state = 2 if TESTS[test](v, limit) else 1
        if state == 4:
            label = None
        if state == 2:
            label = to
        if state in (2, 4):
            last = number
        states.append(state)
        distances.append(v - limit if state in (1, 2) else None)
    return {'label': label, 'last': last, 'states': states, 'distances': distances}


def label_by_steps(start, figures, steps):
    """A step is (among, figure, test, limit, to, gap)."""
    for _, _, test, _, _, gap in steps:
        one_of(test, tuple(TESTS))
        one_of(gap, ('stay', 'drop'))
    refuse_if(len(figures) > 100 or len(steps) > 100, 'Size')
    refuse_if(label_outside(start), 'Label')
    refuse_if(any(figure_outside(v) for v in figures), 'Figure')
    refuse_if(any(outside(len(among), 1, 256) or any(label_outside(v) for v in (*among, to))
                  or outside(place, 1, len(figures)) or figure_outside(limit)
                  for among, place, _, limit, to, _ in steps), 'Step')
    return by_steps(start, figures, steps)


# ------------------------------------------------ section 5: the nearest centre

def nearest_centre(series, centres, leave, least):
    """A centre is (class, numbers)."""
    n = len(series)
    if any(len(numbers) != n for _, numbers in centres):
        raise ValueError('a centre with another number of dates')
    refuse_if(outside(n, 1, 1_000) or len(centres) > 1_000 or len(leave) > 256, 'Size')
    refuse_if(any(label_outside(c) for c in (*leave, *(c for c, _ in centres))), 'Class')
    refuse_if(any(v is not None and outside(v, -1_000_000, 1_000_000)
                  for numbers in (series, *(numbers for _, numbers in centres)) for v in numbers), 'Value')
    refuse_if(outside(least, 1, n), 'Least')

    dates = [i for i in range(n) if series[i] is not None]
    nothing = {'class': None, 'reason': 0, 'place': None, 'D': None, 'next class': None, 'next D': None, 'k': len(dates)}
    if len(dates) < least:
        return {**nothing, 'reason': 1}
    in_use = [(sum((series[i] - numbers[i])**2 for i in dates), place, c)
              for place, (c, numbers) in enumerate(centres, 1)
              if c not in leave and all(numbers[i] is not None for i in dates)]
    if not in_use:
        return {**nothing, 'reason': 2}
    distance, place, c = min(in_use)                     # the first in the list at a tie
    found = {**nothing, 'class': c, 'place': place, 'D': distance}
    others = [centre for centre in in_use if centre[2] != c]
    if others:
        found['next D'], _, found['next class'] = min(others)
    return found


# ------------------------------------------------ section 7: water of a year

def water(radar, wet, index, gap, dry):
    one_of(gap, GAPS)
    one_of(dry, ('drop', 'stay'))
    if (len(radar), len(wet)) != (4, 8):
        raise ValueError('radar has 4 votes and wet has 8')
    refuse_if(any(not_a_vote(v) for v in (*radar, *wet)), 'Vote')
    refuse_if(figure_outside(index), 'Figure')
    seasons = [count(votes, [need] * 4, gap)['answer'] for votes, need in ((radar, 3), (wet[:4], 2), (wet[4:], 2))]
    found = by_steps(0, [*seasons, index], [
        ([0], 1, 'equal', 1, 2, dry),
        ([0, 2], 2, 'equal', 1, 3, 'stay'),
        ([0, 2, 3], 3, 'equal', 1, 4, 'stay'),
        ([2, 3, 4], 4, 'below', 150_000, 0, 'stay')])
    return {**found, 'seasons': seasons}


# ------------------------------------------------ section 8: trees of a year

def trees(y, glc0, glc1, world, sat, last, from_world, from_sat, needs, bands, gap):
    one_of(bands, GAPS)
    one_of(gap, GAPS)
    if len(needs) != 3:
        raise ValueError('needs has three numbers')
    refuse_if(outside(y, 2000, 2199) or any(outside(v, 2000, 2200) for v in (last, from_world, from_sat)), 'Year')
    refuse_if(any(label_outside(c) for c in (glc0, glc1, world, sat)), 'Class')
    refuse_if(any(outside(need, 1, 3) for need in needs), 'Need')

    glc = [vote_of(c, (51, 92)) for c, year in ((glc0, y), (glc1, y + 1)) if year <= last]
    products = [count(glc, [1] * len(glc), bands)['answer'] if glc else 'out',
                'out' if y < from_world else vote_of(world, (1, 1)),
                'out' if y < from_sat else vote_of(sat, (6, 6), (13, 13))]
    votes = [v for v in products if v != 'out']
    return {**count(votes, needs[:len(votes)], gap), 'products': products}


# ------------------------------------------------ a question and its answer

QUESTIONS = {'vote': vote, 'votes': votes_counted, 'steps': label_by_steps, 'centre': nearest_centre,
             'water': water, 'trees': trees}


def answer(question):
    """`question` has the name of the question under 'question', and the arguments of its
    function under their names. The answer is a dictionary, {'refused': name} for a refusal."""
    arguments = dict(question)
    try:
        return QUESTIONS[arguments.pop('question')](**arguments)
    except Refused as why:
        return {'refused': str(why)}
