{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherStems.CompanionReadout where

-- A geometric criterion for detecting the actual companion eta-square
-- product. The initial observation, realized connecting relations, lifts,
-- and zero-reflection proof remain explicit inputs. They are not axioms
-- and this module does not claim that such a tower has been constructed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Properties using (isSetℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Homotopy.Group.Base using (π'Gr≅πGr)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
open import StableStems.Range using (module Stem)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.SteenrodConnecting as Sq
open import HopfInvariantOne.Geometry.HomotopyLES using (πAbMap)
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Reps
import HigherStems.EtaCube as Eta
import HigherStems.EtaWitness as Witness
import HigherStems.EtaReadout as Read
import HigherStems.Eleventh as Eleven
import HigherStems.EleventhEtaFactor as Factor
import HigherStems.CompanionMoore as Moore

ReflectsZeroAt24 : {A B : Pointed₀} → (A →∙ B) → Type₀
ReflectsZeroAt24 {A} {B} p = (v : S₊∙ 24 →∙ A) →
  ST.∣ p ∘∙ v ∣₂ ≡ ST.∣ const∙ (S₊∙ 24) B ∣₂ →
  ST.∣ v ∣₂ ≡ ST.∣ const∙ (S₊∙ 24) A ∣₂

-- Convert the kernel statement furnished by OffDegreeProjection to the
-- actual spherical representatives used in the two eta steps.
abstract
  reflects-from-homotopy : {A B : Pointed₀} (p : A →∙ B) →
    isInjective (πAbMap 22 p) → ReflectsZeroAt24 p
  reflects-from-homotopy {A} {B} p injective v killed =
    isoFunInjective (Reps.At.model 22 A) _ _
      (injective (Reps.At.cl 22 v)
        (Reps.At.natural 22 p v
          ∙ cong (Iso.fun (Reps.At.model 22 B)) killed
          ∙ IsGroupHom.pres1 (π'Gr≅πGr 23 B .snd))
        ∙ sym (IsGroupHom.pres1 (π'Gr≅πGr 23 A .snd)))

private
  -- At the concrete degrees 24 and 25, the alignment in EtaReadout is
  -- a loop of natural-number paths. Its action on cohomology is trivial.
  same-degree : {X : Pointed₀} {d : ℕ} (x : coHomRed d ℤ/2 X) (p : d ≡ d) →
    subst (λ q → coHomRed q ℤ/2 X) p x ≡ x
  same-degree {X} {d} x p =
    cong (λ q → subst (λ e → coHomRed e ℤ/2 X) q x) (isSetℕ d d p refl)
      ∙ substRefl x

module Tower (A₀ A₁ A₂ : Pointed₀)
  (p₀ : A₀ →∙ S₊∙ 13) (p₁ : A₁ →∙ A₀) (p₂ : A₂ →∙ A₁) where

  module C₁ = Cof.PointedArrow p₁
  module C₂ = Cof.PointedArrow p₂

  projection : A₂ →∙ S₊∙ 13
  projection = p₀ ∘∙ (p₁ ∘∙ p₂)

  -- Detecting a lift implies detecting the original map only when this
  -- zero-reflection property of the actual tower projection is proved.
  ReflectsZero : Type₀
  ReflectsZero = ReflectsZeroAt24 projection

  -- Existing degree-exclusion arguments may discharge this one stage
  -- at a time; their conclusions compose along the actual pointed maps.
  reflects-from-stages : ReflectsZeroAt24 p₀ → ReflectsZeroAt24 p₁ →
    ReflectsZeroAt24 p₂ → ReflectsZero
  reflects-from-stages r₀ r₁ r₂ v killed = r₂ v (r₁ (p₂ ∘∙ v)
    (r₀ (p₁ ∘∙ (p₂ ∘∙ v)) (sym (cong ST.∣_∣₂
      (∘∙-assoc p₀ (p₁ ∘∙ p₂) v ∙ cong (p₀ ∘∙_) (∘∙-assoc p₁ p₂ v))) ∙ killed)))

  record LiftData (m : S₊∙ 22 →∙ S₊∙ 13) : Type₀ where
    field
      u₀ : S₊∙ 22 →∙ A₀
      u₁ : S₊∙ 23 →∙ A₁
      u₂ : S₊∙ 24 →∙ A₂
      lift₀ : p₀ ∘∙ u₀ ≡ m
      lift₁ : p₁ ∘∙ u₁ ≡ u₀ ∘∙ Eta.eta 17
      lift₂ : p₂ ∘∙ u₂ ≡ u₁ ∘∙ Eta.eta 18

  module Along (m : S₊∙ 22 →∙ S₊∙ 13) (l : LiftData m) where
    open LiftData l
    module First = Read.At 20 (Eta.eta 17) Witness.sq22 p₁ u₀ u₁ lift₁
    module Second = Read.At 21 (Eta.eta 18) Witness.sq23 p₂ u₁ u₂ lift₂

    record ReadoutData : Type₀ where
      field
        initial : coHomRed 22 ℤ/2 A₀
        middle : coHomRed 23 ℤ/2 A₁
        last : coHomRed 24 ℤ/2 A₂
        first-layer : coHomRed 22 ℤ/2 C₁.Cofiber
        second-layer : coHomRed 23 ℤ/2 C₂.Cofiber
        first-restriction : coHomFun∙ 22 C₁.quotient first-layer ≡ initial
        second-restriction : coHomFun∙ 23 C₂.quotient second-layer ≡ middle
        first-relation : coHomFun∙ 24 First.S.map
          (LES.Sequence.connecting p₁ ℤ/2 23 .fst middle)
          ≡ Sq.SqRed⁺ 22 2 (coHomFun∙ 22 First.S.map first-layer)
        second-relation : coHomFun∙ 25 Second.S.map
          (LES.Sequence.connecting p₂ ℤ/2 24 .fst last)
          ≡ Sq.SqRed⁺ 23 2 (coHomFun∙ 23 Second.S.map second-layer)
        initial-nonzero : ¬ (coHomFun∙ 22 u₀ initial ≡ 0ₕ∙ 22)

    module Detected (r : ReadoutData) where
      open ReadoutData r

      abstract
        middle-nonzero : ¬ (coHomFun∙ 23 u₁ middle ≡ 0ₕ∙ 23)
        middle-nonzero = First.detects-restriction first-layer initial middle first-restriction
          (cong (coHomFun∙ 24 First.S.map)
            (same-degree (LES.Sequence.connecting p₁ ℤ/2 23 .fst middle) First.output-path)
            ∙ first-relation) initial-nonzero

        last-nonzero : ¬ (coHomFun∙ 24 u₂ last ≡ 0ₕ∙ 24)
        last-nonzero = Second.detects-restriction second-layer middle last second-restriction
          (cong (coHomFun∙ 25 Second.S.map)
            (same-degree (LES.Sequence.connecting p₂ ℤ/2 24 .fst last) Second.output-path)
            ∙ second-relation) middle-nonzero

        lift-nonzero : ¬ (ST.∣ u₂ ∣₂ ≡ ST.∣ const∙ (S₊∙ 24) A₂ ∣₂)
        lift-nonzero killed = last-nonzero
          (cong (ST.rec ST.squash₂ (λ f → coHomFun∙ 24 f last)) killed
            ∙ Exact.Functor.constant ℤ/2 24 (S₊∙ 24) A₂ last)

    abstract
      projection-square : projection ∘∙ u₂ ≡ Factor.product-representative m
      projection-square = ∘∙-assoc p₀ (p₁ ∘∙ p₂) u₂
        ∙ cong (p₀ ∘∙_) (∘∙-assoc p₁ p₂ u₂)
        ∙ cong (p₀ ∘∙_) (cong (p₁ ∘∙_) lift₂
          ∙ sym (∘∙-assoc p₁ u₁ (Eta.eta 18))
          ∙ cong (_∘∙ Eta.eta 18) lift₁
          ∙ ∘∙-assoc u₀ (Eta.eta 17) (Eta.eta 18))
        ∙ sym (∘∙-assoc p₀ u₀ Factor.eta-square)
        ∙ cong (_∘∙ Factor.eta-square) lift₀

      product-nonzero : ReflectsZero → ReadoutData →
        ¬ (ST.∣ Factor.product-representative m ∣₂
          ≡ ST.∣ const∙ (S₊∙ 24) (S₊∙ 13) ∣₂)
      product-nonzero reflects r killed = Detected.lift-nonzero r
        (reflects u₂ (cong ST.∣_∣₂ projection-square ∙ killed))

  Data : (S₊∙ 22 →∙ S₊∙ 13) → Type₀
  Data m = Σ[ l ∈ LiftData m ] Along.ReadoutData m l

  -- Uniform data on the actual defining pairs suffices. Eliminations of
  -- mere lifts or bracket membership below target only the empty type.
  module WithData (reflects : ReflectsZero)
    (realize : (p : Factor.Companion.LeftNull) (q : Factor.Companion.RightNull) →
      PT.∥ Data (Factor.companion-representative p q) ∥₁) where

    abstract
      candidate-nonzero : (c : Factor.Companion.Candidate) →
        ¬ (Factor.product c ≡ GroupStr.1g (snd (Stem.G 11 0)))
      candidate-nonzero (x , member) killed = PT.rec isProp⊥
        (λ { ((p , q) , path) → PT.rec isProp⊥
          (λ { (l , r) → Along.product-nonzero (Factor.companion-representative p q) l
            reflects r (cong (ST.map Factor.product-representative) path ∙ killed) })
          (realize p q) }) member

      four-nonzero : (c : Eleven.Candidate) →
        ¬ (pos 4 ℤ[ Stem.G 11 0 ]· fst c ≡ GroupStr.1g (snd (Stem.G 11 0)))
      four-nonzero c killed = PT.rec isProp⊥
        (λ { (d , path) → candidate-nonzero d (sym path ∙ killed) })
        (Factor.four-factors c)

  -- The fixed Moore class removes the right-null choice from the image.
  -- Therefore, for each left witness it suffices to realize one right
  -- witness merely; realization for every right witness is unnecessary.
  module WithOneRight (reflects : ReflectsZero)
    (realize : (p : Factor.Companion.LeftNull) →
      PT.∥ Σ[ q ∈ Factor.Companion.RightNull ]
        Data (Factor.companion-representative p q) ∥₁) where

    abstract
      image-nonzero : (p : Factor.Companion.LeftNull) →
        ¬ (Moore.image p ≡ GroupStr.1g (snd (Stem.G 11 0)))
      image-nonzero p killed = PT.rec isProp⊥
        (λ { (q , (l , r)) → Along.product-nonzero (Factor.companion-representative p q) l
          reflects r (sym (Moore.image-representative p q) ∙ killed) })
        (realize p)

      candidate-nonzero : (c : Factor.Companion.Candidate) →
        ¬ (Factor.product c ≡ GroupStr.1g (snd (Stem.G 11 0)))
      candidate-nonzero (x , member) killed = PT.rec isProp⊥
        (λ { ((p , q) , path) → image-nonzero p
          (Moore.image-representative p q
            ∙ cong (ST.map Factor.product-representative) path ∙ killed) }) member

      four-nonzero : (c : Eleven.Candidate) →
        ¬ (pos 4 ℤ[ Stem.G 11 0 ]· fst c ≡ GroupStr.1g (snd (Stem.G 11 0)))
      four-nonzero c killed = PT.rec isProp⊥
        (λ { (p , path) → image-nonzero p (sym path ∙ killed) })
        (Moore.four-through-marked c)
