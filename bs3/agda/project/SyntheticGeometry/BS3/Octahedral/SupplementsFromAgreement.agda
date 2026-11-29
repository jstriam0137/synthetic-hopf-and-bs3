{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.SupplementsFromAgreement where

-- All these consequences consume the same produced octahedral delooping.
-- The final public closed module supplies its actual marked agreement.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ; zero)
import Cubical.HITs.Truncation as Trunc
import Cubical.Data.Equality.Conversion as Identity
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
import SyntheticGeometry.BS3.Octahedral.PolarMaps as Polar
import SyntheticGeometry.BS3.Octahedral.DeloopingFromAgreement as Delooping
import SyntheticGeometry.BS3.Octahedral.Frames as Frames
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as R
import SyntheticGeometry.BS3.Octahedral.Orbits as O
import SyntheticGeometry.BS3.LoopMultiplication as Loop
import SyntheticGeometry.BS3.DeloopedCoherence as Coherent
import SyntheticGeometry.BS3.AssociahedronFive as Five
import SyntheticGeometry.BS3.HigherRebracketing as Higher
import SyntheticGeometry.BS3.BracketingPaths as Paths
import SyntheticGeometry.BS3.BracketingCoherence as Bracket
open import SyntheticGeometry.BS3.PathChains using (Chain; identity-chain)
import SyntheticGeometry.BS3.QuaternionicCellQuotient as Cell
import SyntheticGeometry.BS3.ClutchingIntoProjectivePlane as Clutching
import SyntheticGeometry.BS3.OctonionicHopf as Octonionic
import SyntheticGeometry.BS3.OrbitMaximalTorus as OrbitTorus

module Construction (agreement : Polar.Agreement) where
  module D = Delooping.Construction agreement using
    (BS3; point; BS3∙; connected; loops-sphere; geometric-contractible; module Consequences)
  open D public using (BS3; point; BS3∙; connected; loops-sphere)

  sphere-to-loops : S₊∙ 3 ≃∙ Ω BS3∙
  sphere-to-loops = invEquiv∙ loops-sphere

  multiply : S₊ 3 → S₊ 3 → S₊ 3
  multiply = Loop.multiply BS3∙ (S₊∙ 3) sphere-to-loops

  laws : Coherent.Laws (S₊∙ 3) multiply
  laws = Coherent.pull-laws BS3∙ sphere-to-loops

  open Coherent.Laws laws public using
    (unit-left; unit-right; reciprocal; inverse-left; inverse-right;
      associator; pentagonator; triangulator)

  module FiveInputs (u v w y z : S₊ 3) = Five.Loops (S₊∙ 3) BS3∙ sphere-to-loops u v w y z
    using (four-faces-path; five-faces-path; associahedron-path)

  open Higher public using (Fillers; normalized-coherent-fillers)
  higher : ∀ {ℓP} {n} (P : Chain n point → Type ℓP)
    → P (identity-chain n point) → (v : Higher.Tuple (S₊ 3) n)
    → P (Higher.as-loop-chain sphere-to-loops n v)
  higher = Higher.higher sphere-to-loops

  module Rebracketing = Bracket.At point using
    (String; identity; string-contractible; evaluate; travel; at-identity;
     Normalized; normal-route; comparisons-contractible; parallel-travel; higher-fill)

  rebracketing : (inputs : ℕ → S₊ 3)
    {i j : ℕ} {a b : Paths.Tree i j} (d e : Paths.Route a b)
    → Paths.Reading.travel-path (λ _ → point)
        (λ n → Identity.pathToEq (sphere-to-loops .fst .fst (inputs n))) d
      ≡ Paths.Reading.travel-path (λ _ → point)
        (λ n → Identity.pathToEq (sphere-to-loops .fst .fst (inputs n))) e
  rebracketing inputs = Bracket.loop-composites point
    (λ n → sphere-to-loops .fst .fst (inputs n))

  module QuaternionicData = D.Consequences.Quaternionic using
    (HP; HP∙; inclusion; classifier; principal; Total; projection; orbit;
     loop-action; free-transitive; projection-fibre; total-coordinates;
     HP0-contractible; HP0-equiv; line; line-point; sphere-total;
     sphere-total-point; trivialize; sphere-fibres; hopf; hopf-pointed;
     hopf-fibre; plane; HP∞; into-infinity; into-infinity-inclusion;
     module Successor)
  module Quaternionic where
    open QuaternionicData public using
      (HP; HP∙; inclusion; classifier; principal; Total; projection; orbit;
       loop-action; free-transitive; projection-fibre; total-coordinates;
       HP0-contractible; HP0-equiv; line; line-point; sphere-total;
       sphere-total-point; trivialize; hopf; hopf-pointed; hopf-fibre;
       plane; HP∞; into-infinity; into-infinity-inclusion; module Successor)
    sphere-fibres : (n : ℕ) (x : HP n)
      → Trunc.∥ fiber (projection n) x ≃ S₊ 3 ∥ 1
    sphere-fibres = QuaternionicData.sphere-fibres connected

  projective-limit : Quaternionic.HP∞ ≃ BS3
  projective-limit = D.Consequences.projective-limit
  module Infinite = D.Consequences.Quaternionic.Infinite connected using (infinity-pointed)
  HP∞∙ : Pointed (ℓ-suc ℓ-zero)
  HP∞∙ = Quaternionic.HP∞ , Quaternionic.into-infinity zero (point , refl)
  projective-limit-pointed : HP∞∙ ≃∙ BS3∙
  projective-limit-pointed = Infinite.infinity-pointed

  module CellGeometry = Cell.Cells BS3∙ using (quotient; suspended-total; module WithSphere)
  module CellSphere = CellGeometry.WithSphere loops-sphere using (cell; fiber-at-point; module Connected)
  module CellClassifier = CellSphere.Connected connected using (classifier-connected; truncation-equiv; truncation-map)
  open CellGeometry public using (quotient; suspended-total)
  open CellSphere public using (cell; fiber-at-point)
  open CellClassifier public using (classifier-connected; truncation-equiv; truncation-map)

  module Plane = Clutching.Construction (S₊∙ 3) BS3∙ sphere-to-loops multiply
    (Loop.unit-left BS3∙ (S₊∙ 3) sphere-to-loops)
    (Loop.unit-right BS3∙ (S₊∙ 3) sphere-to-loops)
    (isConnectedSubtr 2 2 (sphereConnected 3))
    (Loop.preserves BS3∙ (S₊∙ 3) sphere-to-loops)
    using (Plane; map-to-plane; on-line; bundle; extends; vertex; on-vertex;
      vertex-chart; plane-charts; plane-associator)

  module Octonion = Octonionic.Construction BS3∙ sphere-to-loops multiply
    (Loop.unit-left BS3∙ (S₊∙ 3) sphere-to-loops)
    (Loop.unit-right BS3∙ (S₊∙ 3) sphere-to-loops)
    (Loop.preserves BS3∙ (S₊∙ 3) sphere-to-loops)
    (λ x y z → sym (Plane.plane-associator x y z)) using
    (octonion-product; octonion-left-unit; octonion-right-unit; Family; total;
      projection; base-fiber; all-fibers; inclusion; module Plane)

  module LoopOctonion = Octonionic.FromLoops BS3∙ sphere-to-loops using
    (octonion-product; octonion-left-unit; octonion-right-unit; Family; total;
      projection; base-fiber; all-fibers; inclusion; module Plane)

  private
    module TorusMarked = OrbitTorus.Marked
      (λ (w : Frames.Frames) → R.Axes (w .fst)) (λ w → O.Diagonals (w .fst))
      (λ w → O.axes-set (w .fst)) (λ w → O.diagonals-set (w .fst)) using (module Maps)
    module TorusMaps = TorusMarked.Maps Polar.axis-map Polar.diagonal-map
      (λ w a d → agreement (w , a , d)) Polar.axis-groupoid-fibres Polar.diagonal-groupoid-fibres
      using (module Consequences)
  module Torus = TorusMaps.Consequences D.geometric-contractible
    using (maximal-torus; torus-fiber; fiber-coordinate)
