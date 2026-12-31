{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module KappaTowerFactor where

-- The specified κ factors through a suspended three-cell complex
-- with cells 54, 58 and 60. The map into the complex has even
-- degree on the top cell. These are precisely the gaps and the
-- pullback needed for the first three steps of the mod-two tower.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc; zero; _+_)
open import Cubical.Data.Nat.Order using (<→≢)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.Group.Base using (π')
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.CofiberCohomologyConnecting using (module Suspension)
open import HigherStems.ScalarComposition using (degree)
open import SuspensionComposition using (raise; iterate; module Along)
open import SuspendedCofiber using (up; up∙; up∙-composition)
open import ShuffleCohomology using (Null; EmptyAt; suspend-null)
open import KappaConstruction using (Member)
open import LowProducts using (η)
open import EpsilonNu using (ν₂₆)
open import EpsilonBracket using (Representative; module On)
open import KappaProductsExact using (epsilon-zero)
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import FourCell
import FourfoldFactor
import IndexedSuspensions as I
import FourteenBinary as B
import ShuffleCohomology as Shuffle
open ST using (∣_∣₂)

record Factor (x : π' 60 (S₊∙ 46)) : Type₁ where
  constructor through
  field
    D : Pointed₀
    a : S₊∙ 60 →∙ D
    u : D →∙ S₊∙ 46
    null : Null 60 a
    gap₀ : EmptyAt 46 D
    gap₁ : EmptyAt 47 D
    gap₂ : EmptyAt 49 D
    gap₃ : EmptyAt 53 D
    gap₄ : EmptyAt 61 D
    gap₅ : EmptyAt 77 D
    value : ∣ u ∘∙ a ∣₂ ≡ x

private
  abstract
    lift-gap : (n k : ℕ) {A : Pointed₀} → EmptyAt n A → EmptyAt (k + n) (up k A)
    lift-gap n zero h = h
    lift-gap n (suc k) {A} h x = sym (S.up-down {up k A} x)
      ∙ cong (fst (S.up {up k A})) (lift-gap n k {A} h _)
      ∙ IsGroupHom.pres1 (snd (S.up {up k A}))
      where module S = Suspension ℤ/2 (k + n)

    lift-null : (n k : ℕ) {A Z : Pointed₀} (a : A →∙ Z) → Null n a → Null (k + n) (up∙ k a)
    lift-null n zero a h = h
    lift-null n (suc k) a h = suspend-null (k + n) (up∙ k a) (lift-null n k a h)

  along = iterate 31 17 28
  module Cone (g : S₊∙ 29 →∙ S₊∙ 26) (J : S₊∙ 31 →∙ PointedArrow.Cofiber g) where
    module C = Shuffle.Next g J using (D; eighteen; nineteen; twenty-five; twenty-one)
    off = Sphere.Initial.other-degree
    abstract
      one : EmptyAt 33 C.D
      one = FourCell.At.gap J 32 (off 30 31 (λ p → <→≢ (0 , refl) (sym p)))
        (FourCell.At.gap g 32 (off 28 31 (λ p → <→≢ (2 , refl) (sym p)))
          (off 25 32 (λ p → <→≢ (6 , refl) (sym p))))
      high : EmptyAt 49 C.D
      high = FourCell.At.gap J 48 (off 30 47 (λ p → <→≢ (16 , refl) (sym p)))
        (FourCell.At.gap g 48 (off 28 47 (λ p → <→≢ (18 , refl) (sym p)))
          (off 25 48 (λ p → <→≢ (22 , refl) (sym p))))

      factor : (a : S₊∙ 32 →∙ C.D) (u : C.D →∙ S₊∙ 18) →
        Null 32 a → Factor (fst along ∣ u ∘∙ a ∣₂)
      factor a u h = through (up 28 C.D) (up∙ 28 a) (up∙ 28 u) (lift-null 32 28 a h)
        (lift-gap 18 28 {C.D} C.eighteen) (lift-gap 19 28 {C.D} C.nineteen)
        (lift-gap 21 28 {C.D} C.twenty-one) (lift-gap 25 28 {C.D} C.twenty-five)
        (lift-gap 33 28 {C.D} one) (lift-gap 49 28 {C.D} high)
        (sym (Along.computes 31 17 28 (u ∘∙ a) ∙ cong ∣_∣₂ (up∙-composition 28 u a)))

  module For (w : Representative) where
    module J = FourfoldFactor.For (raise 17 9 8 (fst w)) ν₂₆ (η 26) (degree 29 2) using (module At; J)
    module V = On.Four w using (Member; System; value)
    abstract
      represented : (c : V.System) → Factor (fst along (V.value c))
      represented (p , q , r , s , t) = subst (λ y → Factor (fst along y)) (sym (A.factor (epsilon-zero w)))
        (Cone.factor ν₂₆ (J.J p q r) A.a A.U (C.kill A.a (cong fst A.projects)))
        where
        module A = J.At p q r s t
        module C = Shuffle.Next ν₂₆ (J.J p q r)

      filtered : (x : π' 32 (S₊∙ 18)) → V.Member x → T.∥ Factor (fst along x) ∥₁
      filtered x = T.map λ { (c , e) → subst (λ y → Factor (fst along y)) e (represented c) }

  abstract
    filtered : (x : π' 32 (S₊∙ 18)) → Member x → T.∥ Factor (fst along x) ∥₁
    filtered x = T.rec T.squash₁ λ { (w , t) → For.filtered w x t }

open import StableStems.Range using (module Stem)
κ = fst (fst (Stem.stabilize 14 30)) B.κ
abstract
  factors : T.∥ Factor κ ∥₁
  factors = subst (λ y → T.∥ Factor y ∥₁)
    (sym (I.Classes.unpack 59 45 κ (fst along x) (I.through 14 2 28 B.κ))) (filtered x B.bracket)
    where
    x : π' 32 (S₊∙ 18)
    x = fst (fst (Stem.stabilize 14 2)) B.κ
