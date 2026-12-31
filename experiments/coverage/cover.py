#!/usr/bin/env python3
"""Which of the 351 calculations of the catalogue are proved? Writes cover.csv and prints totals.

    cover.py

Status: "proved" (in Vox, from its inputs to its result), "planned" (in a group that has been started), "partly" (some of the calculation, or it from other inputs), "open",
and "outside" (reduces satellite images or applies a trained classifier, by the survey in experiments/reuse). An entry that is proved or planned is not counted as outside.
"""
import collections, csv, json, pathlib
root = pathlib.Path(__file__).resolve().parents[2]
entries = json.loads((root/'reference/catalogue/catalogue.json').read_text())
entries = entries if isinstance(entries, list) else entries['entries']
survey = {int(r['number']): r for r in csv.DictReader(open(root/'experiments/reuse/survey.csv'))}
FIRST = {0, 2, 7, 9, 10, 13, 14, 16, 20, 21, 55, 56, 58, 64, 65, 66, 67, 105, 106, 116}
# 118 (cropping intensity) is proved in native/class_areas and not in native/crops, which divides by the largest area sown in one year, CoRE Stack by the land
# cropped in any year. experiments/reuse/survey.py counts it with the first pipeline.
# Pipelines A to E: an entry that its boundary.md leaves out is not listed.
PLANNED = {}
PROVED = {'change': '''then-now-mode urbanisation-change degradation-change deforestation-change afforestation-change
  crop-intensity-change shrub-change change-class-area''',
 'terrain': '''terrain-proportions terrain-cluster-assignment multi-year-lulc-mode lulc-on-plain-proportions
  lulc-on-slope-proportions lulc-terrain-cluster-assignment terrain-cluster'''}
PROVED |= {'A': '''waterbody-area-and-season waterbody-size-category area-ored-reconstruction seasonal-water-to-cropped-percent
  seasonal-water-share-of-total mean-seasonal-water-and-rabi-ratio waterbody-area-split''',
 'B': '''mann-kendall-trend-code sens-slope mean-annual-precipitation mean-cropping-intensity mean-crop-class-percent
  kharif-to-annual-rainfall-ratio monsoon-onset-range drought-year-rule max-drought-weeks dry-spell-mean-and-max
  mean-runoff-and-deltag ndvi-trend-summary''',
 'C': '''waterbody-watershed-uid waterbody-villages census-area-fallback census-waterbody-matching
  mws-village-overlap village-sc-st-share village-demographics-percent nrega-works-counting nrega-share-by-category''',
 'D': '''deforestation-and-change-maps negligible-risk-threshold geometric-distance-classes modelling-region-id
  relative-deforestation-frequency missing-region-frequency deforestation-density-map adjusted-density-allocation
  annual-expected-deforestation''',
 'E': '''suitability-interval-classification weighted-suitability-overlay final-suitability-class distance-to-feature-raster
  aridity-class aspect-direction-class profile-ranges-to-intervals
  profile-theme-weights site-suitability-patch-score'''}
where = {}
for status, table in (('proved', PROVED), ('planned', PLANNED)):
    for name, ids in table.items():
        for i in ids.split(): where[i] = (status, name)
for i in '''watershed-rasterise nearest-neighbour-alignment standard-meteorological-weeks modis-composite-window-weights
  lulc-share-per-500m-cell cropland-mask moisture-adequacy-window average-dry-spell sinusoidal-grid-mapping
  lulc-alignment-nearest landform-classification'''.split(): where[i] = ('proved', 'joins')
for i in '''scs-curve-number-lookup kharif-area-sown-percent lulc-class-area cropped-area-by-season-count
  standardised-tpi deforestation-density-map distance-to-target-value distance-to-feature-raster'''.split(): where[i] = ('proved', 'completions')
for i in '''stream-order-area-percent ever-cropped-area cropping-intensity observed-afforestation-area fringe-loss-and-degradation-area tree-in-shrubland-transition-area tree-class-area-per-watershed crop-and-tree-cover-area categorical-class-area ever-class-union-area'''.split(): where[i] = ('proved', 'class_areas')
for i in '''lulc-hierarchical-merge lulc-pre-2017-extension lulc-background-year-fill lulc-v3-sandwich-correction lulc-v3-first-year-correction lulc-v4-grouping-flip-table lulc-v4-singlet-correction lulc-v4-doublet-correction lulc-v4-subclass-restoration lulc-v4-incremental-correction lulc-v4-nodata-rule'''.split(): where[i] = ('proved', 'land_cover_years')
for i in '''hourly-to-daily-rainfall et-monthly-and-daily-to-period zonal-mean-centre-then-touched rainfall-completeness-check daily-zonal-mean-timeseries well-depth-change five-year-net-well-depth'''.split(): where[i] = ('proved', 'wells')
for i in '''crop-month-index annual-total-from-daily-rates annual-mean-of-months biome-parameter-lookup gpp-light-use-efficiency moisture-adequacy-30m relative-water-deficit water-use-efficiency drought-return-period-and-intensity'''.split(): where[i] = ('proved', 'water_use')
for i in '''waterbody-polygons-from-lulc mws-centroid waterbody-area-choice zoi-radius zoi-ring-and-area hydrological-year-window'''.split(): where[i] = ('proved', 'zones')
for i in '''watershed-specific-yield-whole-area watershed-specific-yield-known-part aquifer-composition soge-largest-overlap aez-zone-overlap-selection exact-overlap-weighted-mean farm-cropping-intensity agroecological-zone-choice mws-village-overlap'''.split(): where[i] = ('proved', 'overlaps')
for i in '''p-minus-pet baseline-zscore tree-mask-temporal-correction contiguous-forest-period normal-year-kndvi-baseline hazard-event-year-selection signed-resistance-resilience resistance-resilience-classes mean-hazard-class hazard-class-area-per-watershed-year multi-year-fire-images'''.split(): where[i] = ('proved', 'hazards')
for i in '''glc-forest-nonforest modal-tree-mask forest-fringe-ring tree-in-shrubland-context context-temporal-mode tree-masked-canopy-layers overall-tree-change-merge snap-and-mode-resample-10-to-25m large-tree-patch-classification tree-patch-change-code'''.split(): where[i] = ('proved', 'trees')
for i in '''thiessen-evaluation-cells cell-deforestation-residual deforestation-review-code predicted-versus-observed-loss-area'''.split(): where[i] = ('proved', 'judged')
for i in '''waterbody-on-drainage waterbody-type swb-max-catchment-and-stream-order waterbody-wettest-year farthest-boundary-point nearest-water-pixel watersheds-near-point'''.split(): where[i] = ('proved', 'near')
for i in '''monsoon-onset-zone-percentile monsoon-onset-pairs onset-region-assignment rainfall-deviation-percent rainfall-deviation-class'''.split(): where[i] = ('proved', 'onset/rain')
for i in '''drought-week-counts seasonal-indicator-mode drought-causality'''.split(): where[i] = ('proved', 'dry_weeks')
for i in '''equal-area-25m-resample forest-edge-distance deforestation-and-change-maps median-risk-threshold rescaled-geometric-classes dem-slope-degrees'''.split(): where[i] = ('proved', 'forest_maps')
for i in '''mosaic-aet-pet-zones crop-intensity-aet-correction moisture-adequacy-index kharif-drought-return-period-and-intensity kharif-drought-type'''.split(): where[i] = ('proved', 'farm_water')
for i in '''missing-value-sentinels cropping-degradation-area tree-cover-change-indicators class-code-lookup mean-landcover-percent upstream-count-and-fire low-nutrient-area mean-tree-cover-area stream-length-total cropping-intensity-sheet drought-label-counts'''.split(): where[i] = ('proved', 'report_indicators')
for i in '''terrain-slope-aspect site-property-summary profile-classes-to-codes nutrient-zonal-statistics soil-property-zonal-summary'''.split(): where[i] = ('proved', 'sites')
for i in '''ndvi-series-yearly-windows tehsil-gap-closing farm-duplicate-resolution crop-prediction-year-assignment farm-crop-per-year'''.split(): where[i] = ('proved', 'farm_crops')
for i in '''aquifer-yield-lookup drainage-density attribute-rasterisation lithology-class recharge-potential clart-class'''.split(): where[i] = ('proved', 'recharge')
for i in '''mws-pixel-membership mws-group-aggregates india-mask-buffer modis-tile-mosaic int16-quantisation'''.split(): where[i] = ('proved', 'drought_layers')
for i in '''zone-and-watershed-selection elevation-statistics livestock-totals source-value-validation village-record-join group-overview-statistics'''.split(): where[i] = ('proved', 'village_records')
for i in '''village-to-mws-distance-score presence-flags relief-and-relative-elevation village-gp-assignment'''.split(): where[i] = ('proved', 'village_indicators')
for i in '''tehsil-watershed-selection first-intersecting-watershed-join nrega-point-selection facility-inventory nearest-facility-distance'''.split(): where[i] = ('proved', 'places')
for i in '''crop-grid-cells crop-grid-cropped-fraction pixel-area-grid modal-landcover three-year-lulc-mode-with-middle-tie mean-ndvi-and-modal-lulc soil-health-land-cover-mask low-quality-mask-ndvi fire-metrics-per-watershed profile-ranges-to-intervals compute-cn1 slope-gradient'''.split(): where[i] = ('proved', 'grids')
for i in '''kml-site-area'''.split(): where[i] = ('proved', 'overlaps')
for i in '''restoration-class-area cropping-intensity-formula'''.split(): where[i] = ('proved', 'class_areas')
for i in '''combined-slope-plain-share section-composite-mean'''.split(): where[i] = ('proved', 'village_records')
for i in '''seasonal-hydrology-sums caste-share-population cluster-colour-score share-list-remainder stress-count-per-mws caste-group-class hectares-to-acres demand-status-counts'''.split(): where[i] = ('proved', 'village_texts')
for i in '''waterbody-watershed-uid waterbody-max-stream-order waterbody-villages census-waterbody-matching waterbody-pond-merge'''.split(): where[i] = ('proved', 'shapes')
for i in '''dominant-land-cover monthly-gap-fill-45-day time-linear-interpolation sar-16-day-composite monthly-rainfall-total monthly-pet-total heavy-rain-threshold-p95 annual-heavy-rain-metrics annual-fire-radiative-power-metrics annual-high-wind-metrics ndvi-linear-time-interpolation'''.split(): where[i] = ('proved', 'images')
for i in '''et-fldas-regional-zonal zoi-ndvi-series site-ndvi-series site-lulc-area-histogram'''.split(): where[i] = ('proved', 'image_areas')
for i in '''landsat-indices landsat-clean-ndvi modis-ndvi-ndwi cloud-mask-qa-bits chastain-sensor-harmonisation oli-to-etm-harmonisation sensor-harmonisation-to-etm'''.split(): where[i] = ('proved', 'image_values')
for i in '''builtup-label barren-label shrub-correction seasonal-water-label water-ndwi-cleaning agricultural-year-tree-vote'''.split(): where[i] = ('proved', 'image_labels')
for i in '''vegetation-condition-index'''.split(): where[i] = ('proved', 'image_scores')
for i in '''modis-regression-gapfill modis-regression-gapfill ndmi-slope-zoi model-fit-statistics'''.split(): where[i] = ('proved', 'image_fits')
for i in '''et-gap-fill'''.split(): where[i] = ('proved', 'raster_gaps')
for i in '''terrain-mix-difference landcover-transition-summary drought-vs-normal-contrast cropped-class-share waterbody-count-and-decline groundwater-balance-text good-and-bad-year-water-balance latest-populated-year aquifer-stress-decision weighted-drought-weeks dominant-terrain-of-group share-of-mws-vote irrigation-risk rainfall-type-class landuse-advice-thresholds seasonal-water-share-report position-in-region osm-buffer-and-top-waterbodies compactness pattern-rule-engine'''.split(): where[i] = ('proved', 'watershed_texts')
for i in '''spei-1-3-12'''.split(): where[i] = ('proved', 'spei')
for i in '''normalised-difference-index ndvi-regular-composite class-masked-ndvi-series annual-median-kndvi sixteen-day-ndvi-composite'''.split(): where[i] = ('proved', 'image_chains')
for i in '''watershed-area-filter settlement-to-mws'''.split(): where[i] = ('proved', 'shape_chains')
for i in '''village-flag-propagation facility-distance-composite irrigation-and-nrega-score beneficiary-tallies'''.split(): where[i] = ('proved', 'village_chains')
for i in '''block-landuse-weighted-mean matched-area-and-incidence fishery-potential'''.split(): where[i] = ('proved', 'report_chains')
for i in '''nrega-works-counting max-stream-order-catchment'''.split(): where[i] = ('proved', 'shape_chains_2')
for i in '''pet-monthly'''.split(): where[i] = ('proved', 'image_places')
for i in '''cropland-forest-cleaning'''.split(): where[i] = ('proved', 'image_chains_2')
for i in '''pattern-rule-engine'''.split(): where[i] = ('proved', 'pattern_engine')
for i in '''position-in-region compactness'''.split(): where[i] = ('proved', 'outline_figures')
for i in '''river-length-and-area'''.split(): where[i] = ('proved', 'shape_chains_2')
for i in '''spi-28-day'''.split(): where[i] = ('proved', 'rain_scores')
for i in '''aet-random-forest'''.split(): where[i] = ('proved', 'image_places')
for i in '''cropping-frequency-nearest-centroid'''.split(): where[i] = ('proved', 'image_chains_2')
for i in '''monthly-composite-mean'''.split(): where[i] = ('proved', 'image_places')
for i in '''invalid-geometry-repair'''.split(): where[i] = ('proved', 'repaired_outlines')
for i in '''osm-buffer-and-top-waterbodies'''.split(): where[i] = ('proved', 'outline_figures')
PARTLY = {149}    # joins.csv and counted.csv say what each lacks
known = {e['id'] for e in entries}
joins = {int(r['number']) for r in csv.DictReader(open(pathlib.Path(__file__).with_name('joins.csv'))) if r['verdict'] == 'partly'} - {11}
assert not set(where) - known, set(where) - known
rows = []
for n, e in enumerate(entries):
    status, name = ('proved', 'first') if n in FIRST and e['id'] not in where else where.get(e['id'], ('outside' if survey[n]['outside'] else 'open', ''))
    if n in PARTLY or status == 'open' and n in joins: status = 'partly'
    rows.append([n, e['id'], survey[n]['area'], status, name, survey[n]['rating'], survey[n]['only_earth_engine']])
with open(pathlib.Path(__file__).with_name('cover.csv'), 'w', newline='') as f:
    w = csv.writer(f, lineterminator='\n'); w.writerow('number id area status pipeline needs only_earth_engine'.split()); w.writerows(rows)
total = collections.Counter(r[3] for r in rows); print(len(rows), dict(total))
areas = collections.defaultdict(collections.Counter)
for r in rows: areas[r[2]][r[3]] += 1
print('\n| Area | Proved | Partly | Open | Outside |\n|---|---|---|---|---|')
for a, c in areas.items(): print(f"| {a} | {c['proved']} | {c['partly']} | {c['open']} | {c['outside']} |")
