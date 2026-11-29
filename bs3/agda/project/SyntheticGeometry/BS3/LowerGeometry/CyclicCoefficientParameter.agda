{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.CyclicCoefficientParameter where

-- Every actual double-loop coefficient is the square of a lift of the
-- sign generator in a produced degree-two class.  The construction uses
-- the integral doubling kernel and its calibrated native generator.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed.Base
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Int using (ℤ; pos)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.EilenbergMacLane1 as EM
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Bool using (BoolGroup)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import SyntheticGeometry.BS3.LowerGeometry.CentralExtensionData
open import SyntheticGeometry.BS3.LowerGeometry.ClassExtensionMorphism
open import SyntheticGeometry.BS3.LowerGeometry.DoubleLoopTransport
import SyntheticGeometry.BS3.LowerGeometry.ClassExtension as Class
import SyntheticGeometry.BS3.LowerGeometry.SpinKernel as K
import SyntheticGeometry.BS3.LowerGeometry.UniversalDoubleClass as U
import SyntheticGeometry.BS3.LowerGeometry.IntegralCoefficientMap as Integral
import SyntheticGeometry.BS3.FiniteExtensions.PrimitiveSignLift as Primitive

LiftedSquare : ∀ {ℓG ℓY} (G : Group ℓG) (g : G .fst)
  (Y : Pointed ℓY) (level-Y : isOfHLevel 4 (typ Y))
  (v : Double (pt Y)) (f : (EM.EM₁ G , EM.embase) →∙ Y) → Type (ℓ-max ℓG ℓY)
LiftedSquare G g Y level-Y v f =
  let e = FromClass.bundle G (typ Y) level-Y (f .fst) in
  Σ[ s ∈ total e .fst ] (proj e .fst s ≡ g) ×
    (Σ[ d ∈ Double (f .fst EM.embase) ]
      (GroupStr._·_ (total e .snd) s s ≡ vert e .fst d) × (carry (f .snd) d ≡ v))

SquareClass : ∀ {ℓG ℓY} (G : Group ℓG) (g : G .fst)
  (Y : Pointed ℓY) (level-Y : isOfHLevel 4 (typ Y))
  (v : Double (pt Y)) → Type (ℓ-max ℓG ℓY)
SquareClass G g Y level-Y v =
  Σ[ f ∈ ((EM.EM₁ G , EM.embase) →∙ Y) ] LiftedSquare G g Y level-Y v f

private
  module E = Class.Extension BoolGroup K.K K.K-level U.universal
    using (Total; Coefficient; project; vertical; central; vertical-projects; kernel-element; surjects; module Split)
  module G = GroupStr (E.Total .snd)
  module B = GroupStr (BoolGroup .snd)
  ii : GroupHom ℤGroup E.Coefficient
  ii = GroupIso→GroupHom Integral.integers
  integer-vertical : GroupHom ℤGroup E.Total
  integer-vertical = compGroupHom {G = E.Coefficient} ii E.vertical

  module Involution (u : E.Total .fst) (over : E.project .fst u ≡ false)
    (square : G._·_ u u ≡ G.1g) where
    choose : Bool → E.Total .fst
    choose true = G.1g
    choose false = u
    multiply : (a b : Bool) → choose (B._·_ a b) ≡ G._·_ (choose a) (choose b)
    multiply true b = sym (G.·IdL (choose b))
    multiply false true = sym (G.·IdR u)
    multiply false false = sym square
    hom : GroupHom BoolGroup E.Total
    hom = choose , makeIsGroupHom multiply
    projects : (b : Bool) → E.project .fst (hom .fst b) ≡ b
    projects true = IsGroupHom.pres1 (E.project .snd)
    projects false = over
    contradiction : Empty.⊥
    contradiction = U.nonzero (E.Split.nullhomotopy hom projects)

  no-involution : (u : E.Total .fst) → E.project .fst u ≡ false
    → G._·_ u u ≡ G.1g → Empty.⊥
  no-involution = Involution.contradiction

  module Normalize = Primitive.Normalize integer-vertical E.project
    (λ n g → E.central (ii .fst n) g)
    (λ n → E.vertical-projects (ii .fst n)) no-involution using (primitive-lift)

abstract
  normalized : PT.∥ Σ[ s ∈ E.Total .fst ]
    (E.project .fst s ≡ false) ×
      (G._·_ s s ≡ E.vertical .fst (Iso.fun (Integral.integers .fst) (pos 1))) ∥₁
  normalized = PT.map make (E.surjects K.K-connected false)
    where
    make : Σ[ u ∈ E.Total .fst ] E.project .fst u ≡ false
      → Σ[ s ∈ E.Total .fst ] (E.project .fst s ≡ false) ×
        (G._·_ s s ≡ E.vertical .fst (Iso.fun (Integral.integers .fst) (pos 1)))
    make (u , over) = Normalize.primitive-lift u over n square
      where
      defect : Σ[ d ∈ E.Coefficient .fst ] E.vertical .fst d ≡ G._·_ u u
      defect = E.kernel-element (G._·_ u u)
        (IsGroupHom.pres· (E.project .snd) u u ∙ cong₂ B._·_ over over)
      n : ℤ
      n = Iso.inv (Integral.integers .fst) (defect .fst)
      square : G._·_ u u ≡ integer-vertical .fst n
      square = sym (defect .snd)
        ∙ cong (E.vertical .fst) (sym (Iso.sec (Integral.integers .fst) (defect .fst)))

module Realize {ℓ : Level} (Y : Pointed ℓ) (level-Y : isOfHLevel 4 (typ Y))
  (v : Double (pt Y)) where
  private
    module R = Integral.Realize Y level-Y v using (map; transported-value)
    module M = Post BoolGroup K.K-level level-Y U.universal R.map using (postcomposition)
    m = M.postcomposition

  abstract
    pointed : (EM.EM₁ BoolGroup , EM.embase) →∙ Y
    pointed = R.map ∘ U.universal , refl

    pointed-formula : (x : EM.EM₁ BoolGroup)
      → pointed .fst x ≡ Integral.Realize.map Y level-Y v (U.universal x)
    pointed-formula x = refl

    lift-witness : PT.∥ LiftedSquare BoolGroup false Y level-Y v pointed ∥₁
    lift-witness = PT.map build normalized
      where
      build : (Σ[ s ∈ E.Total .fst ] (E.project .fst s ≡ false) ×
          (G._·_ s s ≡ E.vertical .fst (Iso.fun (Integral.integers .fst) (pos 1))))
        → LiftedSquare BoolGroup false Y level-Y v pointed
      build (s , over , square) = map-total m .fst s ,
        (map-proj m s ∙ over) ,
        map-coeff m .fst (Iso.fun (Integral.integers .fst) (pos 1)) ,
        (sym (IsGroupHom.pres· (map-total m .snd) s s)
          ∙ cong (map-total m .fst) square
          ∙ map-vert m (Iso.fun (Integral.integers .fst) (pos 1))) ,
        R.transported-value

  parameter : PT.∥ SquareClass BoolGroup false Y level-Y v ∥₁
  parameter = PT.map (λ z → pointed , z) lift-witness
