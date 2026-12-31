{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ThreeCellOrigin where

-- For a bottom class and its first two nullhomotopies, suspend the
-- tautological class twice before truncating to a 4-type. The truncation
-- retains the Sq² null and gives an actual filling on S⁵.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)

private module ProjectiveCircleTwice where
  -- A nonconstant map S¹ → RP∞ with a specified null of twice the map.
  -- The untruncated mapping space is already a two-element set.

  open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEq; secEq; retEq; invEquiv)
  open import Cubical.Data.Bool using (Bool; false; true; not; not≢const; isSetBool)
  open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
  import Cubical.Data.Empty as Empty
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
  open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (HⁿSⁿ-raw≃G)
  open import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate using (binary)
  open import SuspendedProjectiveClass using (K)
  open import MarkedTripleRise using (twice)

  private
    Maps = S₊∙ 1 →∙ K 1

    code : Maps ≃ Bool
    code = compEquiv (HⁿSⁿ-raw≃G ℤ/2 1) (fst binary)

    recover : (f g : Maps) → fst code f ≡ fst code g → f ≡ g
    recover f g p = sym (retEq code f) ∙ cong (invEq code) p ∙ retEq code g

    raw : ST.∥ Maps ∥₂ → Maps
    raw = ST.rec (isOfHLevelRespectEquiv 2 (invEquiv code) isSetBool) (λ f → f)

    split : (x y : Bool) → (x ≡ y) ⊎ (x ≡ not y)
    split false false = inl refl
    split true true = inl refl
    split false true = inr refl
    split true false = inr refl

    a = fst code (const∙ _ _)

  point : S₊∙ 1 →∙ K 1
  point = invEq code (not a)

  abstract
    live : ¬ (∣ point ∣₂ ≡ 0ₕ∙ 1)
    live p = not≢const a (sym (secEq code (not a)) ∙ cong (fst code) (cong raw p))

  private
    module G = GroupStr (snd (π'Gr 0 (K 1)))

    abstract
      order : ∣ point ∘∙ twice 0 ∣₂ ≡ 0ₕ∙ 1
      order = check (split (fst code z) a)
        where
        z : Maps
        z = point ∘∙ twice 0
        i : fst (π'Gr 0 (S₊∙ 1))
        i = ∣ idfun∙ (S₊∙ 1) ∣₂
        check : (fst code z ≡ a) ⊎ (fst code z ≡ not a) → ∣ z ∣₂ ≡ 0ₕ∙ 1
        check (inl p) = cong ∣_∣₂ (recover z _ p)
        check (inr p) = Empty.rec (live (GroupTheory.·CancelL (π'Gr 0 (K 1)) ∣ point ∣₂
          (sym (cong₂ G._·_ (cong ∣_∣₂ (∘∙-idˡ point)) (cong ∣_∣₂ (∘∙-idˡ point)))
            ∙ sym (IsGroupHom.pres· (snd (π'∘∙Hom 0 point)) i i)
            ∙ cong ∣_∣₂ (recover z point (p ∙ sym (secEq code _))) ∙ sym (G.·IdR _))))

  abstract
    two : point ∘∙ twice 0 ≡ const∙ _ _
    two = cong raw order

open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊∙; sphereElim)
open import Cubical.HITs.Susp using (north; south; merid; suspFun∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.Truncation as T
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-suspend)
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (cup-suspension-natural)
open import HopfInvariantOne.Geometry.SuspensionNormalization using (cup-suspension-standard)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
open import SuspendedProjectiveClass using (K; line; Y; square; unstable)
open import MarkedTripleRise using (twice; ordinary; degree; vanish)
private module Circle = ProjectiveCircleTwice using (live; point; two)

abstract
  preserves : {X : Pointed₀} (n : ℕ) (u : X →∙ K (suc n)) (a : S₊∙ (suc n) →∙ X) →
    ¬ (∣ u ∘∙ a ∣₂ ≡ 0ₕ∙ (suc n)) →
    ¬ (∣ cup-suspend (suc n) u ∘∙ suspFun∙ (fst a) ∣₂ ≡ 0ₕ∙ (suc (suc n)))
  preserves n u a nz q = nz (S.up-injective
    (sym (cup-suspension-standard (suc n) ∣ u ∘∙ a ∣₂)
      ∙ sym (cong ∣_∣₂ (cup-suspension-natural (suc n) u a)) ∙ q
      ∙ sym (IsGroupHom.pres1 (snd S.up))))
    where module S = LES.Suspension ℤ/2 (suc n)

  lift-two : {m : ℕ} {Y : Pointed₀} (f : S₊∙ (suc m) →∙ Y) →
    f ∘∙ twice m ≡ const∙ _ _ →
    suspFun∙ (fst f) ∘∙ twice (suc m) ≡ const∙ _ _
  lift-two {m} f h = cong (suspFun∙ (fst f) ∘∙_) (sym (degree m))
    ∙ ΣPathP (funExt (λ { north → refl ; south → refl ; (merid a i) → refl }) , sym (rUnit refl))
    ∙ ordinary (f ∘∙ twice m) ∙ vanish h

B : Pointed₀
B = T.∥ typ (Y 2) ∥ 6 , T.∣ pt (Y 2) ∣

u : B →∙ K 3
u = T.rec (isOfHLevelPlus 1 (hLevelEM ℤ/2 3)) (fst (line 2)) , snd (line 2)

private
  include : Y 2 →∙ B
  include = T.∣_∣ , refl
  a₂ : S₊∙ 2 →∙ Y 1
  a₂ = suspFun∙ (fst Circle.point)
  a₃ : S₊∙ 3 →∙ Y 2
  a₃ = suspFun∙ (fst a₂)

a : S₊∙ 3 →∙ B
a = include ∘∙ a₃

abstract
  two : Sq⁺∙ 3 2 ∘∙ u ≡ const∙ _ _
  two = constantPointed≡ _ (funExt (T.elim
    (λ b → isOfHLevelPath' 6 (hLevelEM ℤ/2 5) (fst (Sq⁺∙ 3 2) (fst u b)) _)
    (λ t i → fst (square 2 2 (0 , refl) i) t)))

  four : Sq⁺∙ 3 4 ∘∙ u ≡ const∙ _ _
  four = unstable 3 4 (0 , refl) u

  live : ¬ (∣ u ∘∙ a ∣₂ ≡ 0ₕ∙ 3)
  live q = preserves 1 (line 1) a₂
    (preserves 0 (line 0) Circle.point (λ p → Circle.live
      (sym (cong ∣_∣₂ (∘∙-idʳ Circle.point)) ∙ p)))
    (cong ∣_∣₂ (ΣPathP (refl , cong (λ z → cong (fst u) z ∙ snd u) (rUnit refl))) ∙ q)

  left : a ∘∙ twice 2 ≡ const∙ _ _
  left = ∘∙-assoc include a₃ (twice 2)
    ∙ cong (include ∘∙_) (lift-two a₂ (lift-two Circle.point Circle.two))
    ∙ constantPointed≡ _ refl

  finish : (f : S₊∙ 5 →∙ B) → f ≡ const∙ _ _
  finish f = constantPointed≡ f (funExt
    (sphereElim 4 (λ x → isOfHLevelPath' 5 (T.isOfHLevelTrunc 6) (fst f x) (pt B)) (snd f)))
