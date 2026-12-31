{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module KappaSeparation where

-- The octonionic square lies outside the additive class of
-- factorizations containing both constructions of κ.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import HigherStems.ScalarComposition using (degree)
open import SuspensionComposition using (raise)
open import LowProducts using (η)
open import EpsilonNu using (ν₂₆)
open import EpsilonBracket using (Representative; module On)
open import KappaConstruction using (Kappa; Member)
open import KappaMark using (κ₂; project; ModTwo; detects)
open import KappaProductsExact using (epsilon-zero)
import FourfoldFactor
import ShuffleCohomology

module Filtration where
  -- A common class of factorizations for the unstable Moore triple
  -- and stable fourfold brackets. The class is closed under addition.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Nat.Base using (ℕ; suc; zero; _+_)
  open import Cubical.Data.Nat.Order using (<→≢)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.HITs.Susp.Base using (suspFun∙)
  open import Cubical.HITs.Wedge.Base using (∨→∙)
  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Group.Base using (π'; ·π')
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙)
  open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
  open import HopfInvariantOne.Geometry.CofiberCohomologyConnecting using (module Suspension)
  open import HigherStems.ScalarComposition using (degree)
  open import SuspensionComposition using (iterate; module Along)
  open import SuspendedCofiber using (up; up∙; up∙-composition)
  open import SphericalWedge using (module Sum; module Over)
  import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
  import FourCell
  import HigherStems.TodaCofiber as Toda
  import ShuffleCohomology as Shuffle

  open Over ℤ/2
  Group = π' 32 (S₊∙ 18)

  record Factor (x : Group) : Type₁ where
    constructor through
    field
      A : Pointed₀
      a : S₊∙ 32 →∙ A
      u : A →∙ S₊∙ 18
      null : Null 32 a
      low : Gap 18 A
      middle : Gap 25 A
      high : Gap 29 A
      value : ∣ u ∘∙ a ∣₂ ≡ x

  Filtered : Group → Type₁
  Filtered x = T.∥ Factor x ∥₁

  private
    abstract
      combine : (x y : Group) → Factor x → Factor y → Factor (·π' 31 x y)
      combine x y (through A a u h i j k p) (through B b v l m n o q) =
        through S.W S.add (∨→∙ u v) (S.null ℤ/2 h l)
          (gap 18 i m) (gap 25 j n) (gap 29 k o) (S.factors u v ∙ cong₂ (·π' 31) p q)
        where module S = Sum 31 a b

    off = Sphere.Initial.other-degree
    abstract
      suspend : (n k : ℕ) {A : Pointed₀} → Gap n A → Gap (k + n) (up k A)
      suspend n zero h = h
      suspend n (suc k) {A} h x = sym (S.up-down {up k A} x)
        ∙ cong (fst (S.up {up k A})) (suspend n k {A} h _)
        ∙ IsGroupHom.pres1 (snd (S.up {up k A}))
        where module S = Suspension ℤ/2 (k + n)

  abstract
    add : (x y : Group) → Filtered x → Filtered y → Filtered (·π' 31 x y)
    add x y = T.map2 (combine x y)

  -- The cone of Eα has cells 10, 12 and 13 for any α : M → S⁹.
  module Moore (α : PointedArrow.Cofiber (degree 9 2) →∙ S₊∙ 9) where
    private
      d = degree 9 2
      g = suspFun∙ (fst α)
      C = PointedArrow.Cofiber g
      A = up 11 C

      abstract
        gap-cone : (m : ℕ) → Gap m (S₊∙ 10) → Gap (suc m) (S₊∙ 10) →
          Gap (3 + m) (S₊∙ 10) → Gap (3 + m) C
        gap-cone m h i j = FourCell.At.gap g (2 + m)
          (suspend (suc m) 1 {PointedArrow.Cofiber d} (FourCell.At.gap d m h i)) j

        low : Gap 18 A
        low = suspend 7 11 {C} (gap-cone 4 (off 9 3 (<→≢ (5 , refl)))
          (off 9 4 (<→≢ (4 , refl))) (off 9 6 (<→≢ (2 , refl))))

        middle : Gap 25 A
        middle = suspend 14 11 {C} (gap-cone 11 (off 9 10 (λ e → <→≢ (0 , refl) (sym e)))
          (off 9 11 (λ e → <→≢ (1 , refl) (sym e))) (off 9 13 (λ e → <→≢ (3 , refl) (sym e))))

        high : Gap 29 A
        high = suspend 18 11 {C} (gap-cone 15 (off 9 14 (λ e → <→≢ (4 , refl) (sym e)))
          (off 9 15 (λ e → <→≢ (5 , refl) (sym e))) (off 9 17 (λ e → <→≢ (7 , refl) (sym e))))

        top : Gap 32 A
        top = suspend 21 11 {C} (gap-cone 18 (off 9 17 (λ e → <→≢ (7 , refl) (sym e)))
          (off 9 18 (λ e → <→≢ (8 , refl) (sym e))) (off 9 20 (λ e → <→≢ (10 , refl) (sym e))))

        factor : (u : C →∙ S₊∙ 7) (a : S₊∙ 21 →∙ C) →
          Factor (fst (iterate 20 6 11) ∣ u ∘∙ a ∣₂)
        factor u a = through A (up∙ 11 a) (up∙ 11 u) (λ x →
          cong (coHomFun∙ 32 (up∙ 11 a)) (top x) ∙ IsGroupHom.pres1 (snd (coHomHom∙ 32 (up∙ 11 a))))
          low middle high (sym (Along.computes 20 6 11 (u ∘∙ a) ∙ cong ∣_∣₂ (up∙-composition 11 u a)))

    module At (f : S₊∙ 10 →∙ S₊∙ 7) (β : S₊∙ 19 →∙ PointedArrow.Cofiber (degree 9 2)) where
      private module T₀ = Toda.For f g (suspFun∙ (fst β))
      abstract
        filtered : (x : π' 21 (S₊∙ 7)) → T₀.Bracket.Member x → Filtered (fst (iterate 20 6 11) x)
        filtered x m = T.map (λ { (p , q , e) →
          subst (λ z → Factor (fst (iterate 20 6 11) z)) e
            (factor (T₀.extension p) (T₀.coextension q)) }) (T₀.present (x , m))

  -- The second cone in the fourfold construction has cells 26, 30 and 32.
  module Four (g : S₊∙ 29 →∙ S₊∙ 26) (J : S₊∙ 31 →∙ PointedArrow.Cofiber g) where
    private module C = Shuffle.Next g J

    abstract
      high : Gap 29 C.D
      high = FourCell.At.gap J 28 (off 30 27 (<→≢ (2 , refl)))
        (FourCell.At.gap g 28 (off 28 27 (<→≢ (0 , refl))) (off 25 28 (λ e → <→≢ (2 , refl) (sym e))))

      factor : (a : S₊∙ 32 →∙ C.D) (u : C.D →∙ S₊∙ 18) →
        Null 32 a → Factor ∣ u ∘∙ a ∣₂
      factor a u n = through C.D a u n C.eighteen C.twenty-five high refl

private module F = Filtration
import SigmaIndivisible as Test
open import Cubical.Homotopy.Group.Base using (·π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import StableStems.Range using (module Stem)
import MarkedSigmaSquare as SquareMark

private
  module For (w : Representative) where
    module J = FourfoldFactor.For (raise 17 9 8 (fst w)) ν₂₆ (η 26) (degree 29 2)
    module V = On.Four w
    abstract
      represented : (c : V.System) → F.Factor (V.value c)
      represented (p , q , r , s , t) = subst F.Factor (sym (A.factor (epsilon-zero w)))
        (F.Four.factor ν₂₆ (J.J p q r) A.a A.U (C.kill A.a (cong fst A.projects)))
        where
        module A = J.At p q r s t
        module C = ShuffleCohomology.Next ν₂₆ (J.J p q r)

    abstract
      filtered : (x : F.Group) → V.Member x → F.Filtered x
      filtered x = T.map λ { (c , e) → subst F.Factor e (represented c) }

  up = GroupEquiv→GroupHom (Stem.stabilize 14 2)

abstract
  filtered : (x : F.Group) → Member x → F.Filtered x
  filtered x = T.rec T.squash₁ λ { (w , t) → For.filtered w x t }

  excludes : ¬ F.Filtered (SquareMark.class 2)
  excludes = T.rec isProp⊥ λ { (F.through A a u k h i j e) → Test.no-factor a u k h i j (sym e) }

Tested : fst (Stem.G 14 0) → Type₁
Tested x = F.Filtered (fst up x)

abstract
  addition : (x y : fst (Stem.G 14 0)) → Tested x → Tested y → Tested (·π' 29 x y)
  addition x y h i = subst F.Filtered (sym (IsGroupHom.pres· (snd up) x y)) (F.add _ _ h i)

  kappa : (x : fst (Stem.G 14 0)) → Kappa x → Tested x
  kappa x = filtered (fst up x)

  square : ¬ Tested SquareMark.value
  square h = excludes (subst F.Filtered (SquareMark.stabilizes 2) h)

σ²₂ : ModTwo
σ²₂ = project SquareMark.value

abstract
  high : ¬ (Member (SquareMark.class 2))
  high t = excludes (filtered _ t)

  outside : ¬ (Kappa SquareMark.value)
  outside t = high (subst Member (SquareMark.stabilizes 2) t)

  separate : ¬ (κ₂ ≡ σ²₂)
  separate e = outside (transport (sym (detects SquareMark.value)) (sym e))
