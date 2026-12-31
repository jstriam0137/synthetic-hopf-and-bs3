{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EightFourReduction where

-- For a comparison with a two-divisible kernel, the binary part
-- of the source determines the projected boundary uniquely. A
-- C₁₆ summand in the boundary has image of exponent at most eight.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.Data.Fin.Arithmetic using (+ₘ-comm)
open import Cubical.Data.Sigma using (_×_; ≡-×)
open import Cubical.Relation.Nullary using (Discrete)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm; inverse)
open import StemThree.FiniteFamilyBound using (Bound)
open import ChosenCharts using (C; _⊕_)
open import KleinByKlein using (Model)
open import BinaryFlagChart using (Bit; Plane)
open import ThreeByThree using (Period)
open import RelativeMultiple using (Killed)
open import EightFourComplement using (X; Z; eight)
import EightFourComplement
import DivisibleKernelImage
import ProjectedBoundary
import PeriodCharts as P
open IsGroupHom

Q = (Z ⊕ C 3) ⊕ (Model ⊕ C 3)
N = C 16 ⊕ C 4

private
  binary : GroupHom X Q
  binary = (λ x → (fst x , fzero) , (snd x , fzero)) , makeIsGroupHom (λ _ _ → refl)
  project : GroupHom Q X
  project = (λ z → fst (fst z) , fst (snd z)) , makeIsGroupHom (λ _ _ → refl)

  abstract
    source : Killed 24 Q
    source = P.both {Z ⊕ C 3} {Model ⊕ C 3} 24
      (P.both {Z} {C 3} 24 (P.both {C 8} {C 4} 24 (P.period 7 3) (P.period 3 6)) (P.period 2 8))
      (P.both {Model} {C 3} 24 (P.both {C 4} {Plane} 24 (P.period 3 6)
        (P.both {Bit} {Bit} 24 (P.period 1 12) (P.period 1 12))) (P.period 2 8))

    incoming : Killed 16 N
    incoming = P.both {C 16} {C 4} 16 (P.period 15 1) (P.period 3 4)

    commute : Comm X
    commute ((x , y) , z , a , b) ((u , v) , w , c , d) =
      ≡-× (≡-× (+ₘ-comm x u) (+ₘ-comm y v))
        (≡-× (+ₘ-comm z w) (≡-× (+ₘ-comm a c) (+ₘ-comm b d)))

module At {A B W G : Group₀} (c : Comm A)
  (E : GroupHom A G) (i : GroupHom A W) (d : GroupHom B W)
  (divide : (x : fst A) → isInKer i x →
    T.∥ Σ[ y ∈ fst A ] isInKer i y × (pos 2 ℤ[ A ]· y ≡ x) ∥₁)
  (previous : (x : fst A) → isInKer E x → isInIm d (fst i x))
  (lifts : (v : fst B) → Period 16 B v → isInIm i (fst d v))
  (a : GroupEquiv Q A) (b : GroupEquiv N B) where
  private
    j = compGroupHom binary (GroupEquiv→GroupHom a)
    r = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv a)) project
    module Compare = DivisibleKernelImage.At c i divide 3 3 (P.along 24 a source)
    abstract
      same : (x y : fst A) → fst i x ≡ fst i y → fst r x ≡ fst r y
      same x y t = sym (snd (inverse 8 3 3 1 refl) X (fst r x) (eight _))
        ∙ cong (pos 3 ℤ[ X ]·_) (sym (homPresℤ· r x (pos 3))
          ∙ cong (fst r) (Compare.agree x y t) ∙ homPresℤ· r y (pos 3))
        ∙ snd (inverse 8 3 3 1 refl) X (fst r y) (eight _)

    module Lifted = ProjectedBoundary.Along d i r (λ v → lifts v (P.along 16 b incoming v)) same
    f = compGroupHom (GroupEquiv→GroupHom b) Lifted.boundary
    module Reduce = ProjectedBoundary.Shorten 15 6 commute f
    module D = Reduce.At (eight Reduce.x)

  q = compGroupHom j E
  boundary = D.reduced

  abstract
    cover : (x : fst X) → isInKer q x → isInIm boundary x
    cover x t = D.cover x (T.map (λ { (v , u) → invEq (fst b) v ,
      cong (fst Lifted.boundary) (secEq (fst b) v) ∙ u ∙ cong (fst project) (retEq (fst a) (fst binary x)) })
      (Lifted.cover (fst j x) (previous _ t)))

  chart : Bound 16 (fst G) → Discrete (fst G) → GroupEquiv Model G
  chart small dec = EightFourComplement.At.chart q small dec boundary cover
