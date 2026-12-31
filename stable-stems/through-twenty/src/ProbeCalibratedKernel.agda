{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeCalibratedKernel where

-- A choice of three coefficient readers for the transgressions in
-- degree 60, uniform in the integral representative of the equation.

open import Cubical.Foundations.Prelude

private module ProbeCalibrationMatrix where
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)

  private module ProbeCalibrationSpan where
    open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
    open import Cubical.Data.List.Base using ([]; _∷_)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Homotopy.Connected using (isConnectedSubtr)
    open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM; isHomogeneousEM)
    open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; _+ₕ∙_)
    open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
    open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
    open import AdamsTerms using (H)
    open import SuspendedProjectiveClass using (K)
    open import Cubical.HITs.SetTruncation using (∣_∣₂)
    open IsGroupHom
    open import ProbeCalibratedBasis

    open import ProbeCalibrationClasses
    open import BinarySubspace using (Subspace; pull; has; add; prop; base)
    open import SteenrodCoefficient using (module Window)
    open import ProbeComparisonProduct using (module Split; _∧c_)

    module Nine = Window 50 9 using (module Basis; all; on-point; u)
    module Seven = Window 52 7 using (module Basis; all; on-point; u)
    module One = Window 58 1 using (module Basis; all; on-point; u)

    private
      module F = Functor ℤ/2 60 using (compose; homotopy)
      module T₁ = Split 60 (20 , refl) {K 53} {K 59}
        (isConnectedSubtr 42 12 (isConnectedEM 53)) (isConnectedSubtr 42 18 (isConnectedEM 59))
        using (D; combine; l; p; q; r)
      module T₂ = Split 60 (20 , refl) {K 51} {T₁.D}
        (isConnectedSubtr 42 10 (isConnectedEM 51))
        (isConnectedSubtr 42 12 (isConnectedEM 53) ∧c isConnectedSubtr 42 18 (isConnectedEM 59))
        using (combine; l; q; r)

    module On (g₉ : Nine.Basis.Generate) (g₇ : Seven.Basis.Generate) (g₁ : One.Basis.Generate)
      (P : Subspace (H Y 60)) (test : (i : Label) → has P (word i)) where
      private
        P0 = pull P (coHomHom∙ 60 q₃)
        P1 = pull P (coHomHom∙ 60 q₅)
        P2 = pull P (coHomHom∙ 60 q₆)

        abstract
          line0 : (x : fst (H (K 51) 60)) → has P (coHomFun∙ 60 q₃ x)
          line0 = Nine.all g₉ (has P0) (prop P0) (base P0) (add P0)
            (subst (has P) (sym
               (cong (coHomFun∙ 60 q₃) (sym (Nine.on-point (6 ∷ 2 ∷ 1 ∷ []) refl)
                   ∙ transportRefl (SqRed⁺ 54 6 (SqRed⁺ 52 2 (SqRed⁺ 51 1 Nine.u))))
                 ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl))) (test a₆₂₁) ,
             subst (has P) (sym
               (cong (coHomFun∙ 60 q₃) (sym (Nine.on-point (6 ∷ 3 ∷ []) refl)
                   ∙ transportRefl (SqRed⁺ 54 6 (SqRed⁺ 51 3 Nine.u)))
                 ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl))) (test a₆₃) ,
             subst (has P) (sym
               (cong (coHomFun∙ 60 q₃) (sym (Nine.on-point (7 ∷ 2 ∷ []) refl)
                   ∙ transportRefl (SqRed⁺ 53 7 (SqRed⁺ 51 2 Nine.u)))
                 ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl))) (test a₇₂) ,
             subst (has P) (sym
               (cong (coHomFun∙ 60 q₃) (sym (Nine.on-point (8 ∷ 1 ∷ []) refl)
                   ∙ transportRefl (SqRed⁺ 52 8 (SqRed⁺ 51 1 Nine.u)))
                 ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl))) (test a₈₁) ,
             subst (has P) (sym
               (cong (coHomFun∙ 60 q₃) (sym (Nine.on-point (9 ∷ []) refl)
                   ∙ transportRefl (SqRed⁺ 51 9 Nine.u))
                 ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl))) (test a₉) , tt)

          line1 : (x : fst (H (K 53) 60)) → has P (coHomFun∙ 60 q₅ x)
          line1 = Seven.all g₇ (has P1) (prop P1) (base P1) (add P1)
            (subst (has P) (sym
               (cong (coHomFun∙ 60 q₅) (sym (Seven.on-point (4 ∷ 2 ∷ 1 ∷ []) refl)
                   ∙ transportRefl (SqRed⁺ 56 4 (SqRed⁺ 54 2 (SqRed⁺ 53 1 Seven.u))))
                 ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl))) (test b₄₂₁) ,
             subst (has P) (sym
               (cong (coHomFun∙ 60 q₅) (sym (Seven.on-point (5 ∷ 2 ∷ []) refl)
                   ∙ transportRefl (SqRed⁺ 55 5 (SqRed⁺ 53 2 Seven.u)))
                 ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl))) (test b₅₂) ,
             subst (has P) (sym
               (cong (coHomFun∙ 60 q₅) (sym (Seven.on-point (6 ∷ 1 ∷ []) refl)
                   ∙ transportRefl (SqRed⁺ 54 6 (SqRed⁺ 53 1 Seven.u)))
                 ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl))) (test b₆₁) ,
             subst (has P) (sym
               (cong (coHomFun∙ 60 q₅) (sym (Seven.on-point (7 ∷ []) refl)
                   ∙ transportRefl (SqRed⁺ 53 7 Seven.u))
                 ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl))) (test b₇) , tt)

          line2 : (x : fst (H (K 59) 60)) → has P (coHomFun∙ 60 q₆ x)
          line2 = One.all g₁ (has P2) (prop P2) (base P2) (add P2)
            (subst (has P) (sym
               (cong (coHomFun∙ 60 q₆) (sym (One.on-point (1 ∷ []) refl)
                   ∙ transportRefl (SqRed⁺ 59 1 One.u))
                 ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl))) (test c₁) , tt)

          tail : (w : fst (H T₁.D 60)) → has P (coHomFun∙ 60 T₂.q w)
          tail w = subst (has P) (sym (cong (coHomFun∙ 60 T₂.q) (T₁.combine w)
            ∙ pres· (snd (coHomHom∙ 60 T₂.q)) (coHomFun∙ 60 T₁.p x) (coHomFun∙ 60 T₁.q y)
            ∙ cong₂ _+ₕ∙_ (F.compose T₂.q T₁.p x ∙ F.homotopy _ q₅ (λ _ → refl) x)
                           (F.compose T₂.q T₁.q y ∙ F.homotopy _ q₆ (λ _ → refl) y)))
            (add P _ _ (line1 x) (line2 y))
            where
            x : fst (H (K 53) 60)
            x = coHomFun∙ 60 T₁.l w
            y : fst (H (K 59) 60)
            y = coHomFun∙ 60 T₁.r w

      abstract
        all : (z : fst (H Y 60)) → has P z
        all z = subst (has P) (sym (T₂.combine z))
          (add P _ _ (line0 (coHomFun∙ 60 T₂.l z)) (tail (coHomFun∙ 60 T₂.r z)))

  open import Cubical.Data.Bool using (Bool; false; true)
  open import Cubical.Data.List.Base using (List; []; _∷_)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Data.Unit using (tt; Unit)
  open import Cubical.Algebra.AbGroup.Base
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙; _+ₕ∙_)
  open import AdamsTerms using (H; module At)
  open IsGroupHom
  open import ProbeCalibratedBasis

  open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
  open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
  open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
  open import ProbeCalibrationClasses
  open import ProbeCalibrationAxes using (fromᵥ; fromχ)
  open import ProbeCalibrationTests
  open ProbeCalibrationSpan using (module Nine; module Seven; module One)

  open import SteenrodCoefficient using (module Window)

  private
    module A = AbGroupStr (snd (H Y 60))
    module B = AbGroupStr (snd Scalars)

    _⊕_ : Test → Test → Test
    f ⊕ g = test (addGroupHom (H Y 60) Scalars (read f) (read g))
      (λ i → bit f i B.+ bit g i) (λ i → cong₂ B._+_ (acts f i) (acts g i))

    Line = fst (H Y 60) × Test
    matrix : List Line → List S.Entry
    matrix [] = []
    matrix ((u , t) ∷ ts) = (u , read t) ∷ matrix ts

    add-if : Bool → fst (H Y 60) → fst (H Y 60) → fst (H Y 60)
    add-if false u v = v
    add-if true u v = u +ₕ∙ v

    -- Ignore zero entries by computation, then only three additions
    -- remain in the longest column.
    column : List Line → Label → fst (H Y 60)
    column [] i = 0ₕ∙ 60
    column ((u , t) ∷ ts) i = add-if (bit t i) u (column ts i)

    Zero : List Line → fst (H Y 60) → Type
    Zero [] z = Unit
    Zero ((u , t) ∷ ts) z = (fst (read t) z ≡ false) × Zero ts z

    abstract
      fold : (b : Bool) (x y : fst (H Y 60)) → S.scale x b +ₕ∙ y ≡ add-if b x y
      fold false x y = A.+IdL y
      fold true x y = refl

      action : (s : List Line) (i : Label) → fst (S.decode (matrix s)) (word i) ≡ column s i
      action [] i = refl
      action ((u , t) ∷ ts) i = cong₂ _+ₕ∙_ (cong (S.scale u) (acts t i)) (action ts i)
        ∙ fold (bit t i) u (column ts i)

      vanish : (s : List Line) (z : fst (H Y 60)) → Zero s z → fst (S.decode (matrix s)) z ≡ 0ₕ∙ 60
      vanish [] z _ = refl
      vanish ((u , t) ∷ ts) z (a , b) = cong₂ _+ₕ∙_ (cong (S.scale u) a) (vanish ts z b) ∙ A.+IdL _

      twice-right : (x y : fst (H Y 60)) → (x +ₕ∙ y) +ₕ∙ y ≡ x
      twice-right x y = sym (A.+Assoc x y y) ∙ cong (x +ₕ∙_) (At.red-two Y 60 y) ∙ A.+IdR x

      diagonal : (x y t : fst (H Y 60)) → t +ₕ∙ ((x +ₕ∙ (y +ₕ∙ t)) +ₕ∙ y) ≡ x
      diagonal x y t = cong (t +ₕ∙_)
        (cong (λ u → (x +ₕ∙ u) +ₕ∙ y) (A.+Comm y t)
        ∙ sym (A.+Assoc x (t +ₕ∙ y) y) ∙ cong (x +ₕ∙_) (twice-right t y))
        ∙ A.+Comm t (x +ₕ∙ t) ∙ twice-right x t

    -- Values on the first coordinate of the target.
    weight₁ weight₂ weight₃ : Word → Bool
    weight₁ (6 ∷ 2 ∷ 1 ∷ []) = true
    weight₁ _ = false
    weight₂ (7 ∷ 2 ∷ []) = true
    weight₂ (9 ∷ []) = true
    weight₂ _ = false
    weight₃ (9 ∷ []) = true
    weight₃ _ = false

    -- Seven independent constraints obtained by restriction to the two
    -- auxiliary axes. The 9 coefficient on the v axis removes the unwanted
    -- b₄₂₁ from each of the integral readings in which it occurs.
    χ₉ χ₁₀ χ₁₁ χ₁₃ v₆ v₇ v₉ : Word → Bool
    χ₉ (9 ∷ 4 ∷ 1 ∷ []) = true
    χ₉ _ = false
    χ₁₀ (10 ∷ 3 ∷ 1 ∷ []) = true
    χ₁₀ _ = false
    χ₁₁ (11 ∷ 2 ∷ 1 ∷ []) = true
    χ₁₁ _ = false
    χ₁₃ (10 ∷ 3 ∷ 1 ∷ []) = true
    χ₁₃ (13 ∷ 1 ∷ []) = true
    χ₁₃ _ = false
    v₆ (6 ∷ 3 ∷ []) = true
    v₆ _ = false
    v₇ (7 ∷ 2 ∷ []) = true
    v₇ (9 ∷ []) = true
    v₇ _ = false
    v₉ (9 ∷ []) = true
    v₉ _ = false

  module With (ext : Nine.Basis.Extend) where
    private
      d = Direct.result ext
    e₁ e₂ e₃ : Reading
    e₁ = read (d weight₁)
    e₂ = read (d weight₂)
    e₃ = read (d weight₃)

    private
      abstract
        read₂ : (r : Test) → fst (read r) κ₂ ≡ bit r a₇₂ B.+ bit r b₅₂
        read₂ r = cong (fst (read r)) middle ∙ pres· (snd (read r)) _ _
          ∙ cong₂ B._+_ (acts r a₇₂) (acts r b₅₂)

        read₃ : (r : Test) → fst (read r) κ₃ ≡ bit r a₉ B.+ (bit r a₈₁ B.+ (bit r a₇₂ B.+ bit r b₅₂))
        read₃ r = cong (fst (read r)) last ∙ pres· (snd (read r)) _ _
          ∙ cong₂ B._+_ (acts r a₉) (pres· (snd (read r)) _ _
            ∙ cong₂ B._+_ (acts r a₈₁) (read₂ r))

    -- In particular these rows are dual to the three transgressions.
    abstract
      dual₁₁ : fst e₁ κ₁ ≡ true
      dual₁₁ = acts (d weight₁) a₆₂₁
      dual₁₂ : fst e₁ κ₂ ≡ false
      dual₁₂ = read₂ (d weight₁)
      dual₁₃ : fst e₁ κ₃ ≡ false
      dual₁₃ = read₃ (d weight₁)
      dual₂₁ : fst e₂ κ₁ ≡ false
      dual₂₁ = acts (d weight₂) a₆₂₁
      dual₂₂ : fst e₂ κ₂ ≡ true
      dual₂₂ = read₂ (d weight₂)
      dual₂₃ : fst e₂ κ₃ ≡ false
      dual₂₃ = read₃ (d weight₂)
      dual₃₁ : fst e₃ κ₁ ≡ false
      dual₃₁ = acts (d weight₃) a₆₂₁
      dual₃₂ : fst e₃ κ₂ ≡ false
      dual₃₂ = read₂ (d weight₃)
      dual₃₃ : fst e₃ κ₃ ≡ true
      dual₃₃ = read₃ (d weight₃)

    module Complete (extχ : Window.Basis.Extend 45 14) (g₉ : Nine.Basis.Generate)
      (g₇ : Seven.Basis.Generate) (g₁ : One.Basis.Generate) where

      private
        v = Second.result ext
        c = Integral.result extχ

        rest : List Line
        rest = (word a₈₁ , c χ₉ ⊕ v v₉) ∷ (word a₆₃ , c χ₁₀ ⊕ v v₉) ∷
               (word b₇ , v v₇) ∷ (word b₆₁ , v v₆) ∷ (word b₅₂ , c χ₁₁) ∷
               (word b₄₂₁ , v v₉) ∷ (word c₁ , c χ₁₃ ⊕ v v₉) ∷ []

        rows : List Line
        rows = (κ₁ , d weight₁) ∷ (κ₂ , d weight₂) ∷ (κ₃ , d weight₃) ∷ rest

        abstract
          identity : (i : Label) → column rows i ≡ word i
          identity a₉ = cong (κ₂ +ₕ∙_) (cong₂ _+ₕ∙_ last (A.+IdR (word a₈₁)))
            ∙ diagonal (word a₉) (word a₈₁) κ₂
          identity a₇₂ = cong₂ _+ₕ∙_ middle (A.+IdR (word b₅₂)) ∙ twice-right (word a₇₂) (word b₅₂)
          identity a₈₁ = A.+IdR (word a₈₁)
          identity a₆₃ = A.+IdR (word a₆₃)
          identity a₆₂₁ = A.+IdR (word a₆₂₁)
          identity b₇ = A.+IdR (word b₇)
          identity b₆₁ = A.+IdR (word b₆₁)
          identity b₅₂ = A.+IdR (word b₅₂)
          identity b₄₂₁ = A.+IdR (word b₄₂₁)
          identity c₁ = A.+IdR (word c₁)

          recover : (z : fst (H Y 60)) → fst (S.decode (matrix rows)) z ≡ z
          recover = ProbeCalibrationSpan.On.all g₉ g₇ g₁ (S.correct (matrix rows))
            (λ i → action rows i ∙ identity i)

          remove : (z : fst (H Y 60)) → coHomFun∙ 60 fromᵥ z ≡ 0ₕ∙ 60 →
            coHomFun∙ 60 fromχ z ≡ 0ₕ∙ 60 → Zero rest z
          remove z a b = cong₂ B._+_ (ic χ₉) (iv v₉) , cong₂ B._+_ (ic χ₁₀) (iv v₉) ,
            iv v₇ , iv v₆ , ic χ₁₁ , iv v₉ , cong₂ B._+_ (ic χ₁₃) (iv v₉) , tt
            where
            iv : (w : Word → Bool) → fst (read (v w)) z ≡ false
            iv w = cong (fst (Second.X.χ ext w)) a ∙ pres1 (snd (Second.X.χ ext w))
            ic : (w : Word → Bool) → fst (read (c w)) z ≡ false
            ic w = cong (fst (Integral.X.χ extχ w)) b ∙ pres1 (snd (Integral.X.χ extχ w))

      abstract
        kernel : (z : fst (H Y 60)) → coHomFun∙ 60 fromᵥ z ≡ 0ₕ∙ 60 →
          coHomFun∙ 60 fromχ z ≡ 0ₕ∙ 60 →
          S.scale κ₁ (fst e₁ z) +ₕ∙ (S.scale κ₂ (fst e₂ z) +ₕ∙ S.scale κ₃ (fst e₃ z)) ≡ z
        kernel z a b = sym (cong (S.scale κ₁ (fst e₁ z) +ₕ∙_) (cong (S.scale κ₂ (fst e₂ z) +ₕ∙_)
          (cong (S.scale κ₃ (fst e₃ z) +ₕ∙_) (vanish rest z (remove z a b)) ∙ A.+IdR _)))
          ∙ recover z

private module ProbeCalibrationRestriction where
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Equiv using (invEq; retEq)
  open import Cubical.Data.List.Base using ([]; _∷_)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Connected using (isConnectedSubtr)
  open import Cubical.Algebra.AbGroup.Base
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)
  open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
  open import HopfInvariantOne.Geometry.ProductCohomologyRange using (left-inclusion)
  open import AdamsTerms using (H; module At)
  open import SuspendedProjectiveClass using (K)
  open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
  open IsGroupHom
  open import ProbeCalibratedBasis

  open import TowerProbeEquations using (target; module I; module C; module From)
  open import TowerProbe using (G; iv)
  open import TowerProbeFibres using (p)
  open import ProbeTargetCover using (h; connected)
  open import ProbeTargetWords using (s₅)
  open import ProbeAxesValues using (module Second; u₅₁)
  open import ProbeBeforeSeven using (q)
  open import ProbeComparisonEntries using (iG)
  open import ProbeCalibrationAxes using (along-v; fromᵥ)
  open import BinarySubspace using (Subspace; has; kernelOf)
  open import SteenrodCoefficient using (module Window)
  import TowerProbeComparison as E
  import TowerProbeRange
  import StableFiberPullback
  import ProbeBeforeSeven

  -- At degree 60 the integral equation may contribute Sq⁵h. On the v
  -- coordinate this is Sq⁵ Sq³ Sq¹ and hence vanishes by the Adem relations.
  Span = (P : Subspace (H target 60)) → has P s₅ → (x : fst (H target 60)) → has P x

  private
    module A = At (K 51)
    module B = AbGroupStr (snd (H (K 51) 60))
    module W = Window 50 9 using (module G; module R)
    module F = Functor ℤ/2 60 using (compose; homotopy)

    abstract
      vanished : SqRed⁺ 55 5 (SqRed⁺ 52 3 (SqRed⁺ 51 1 u₅₁)) ≡ 0ₕ∙ 60
      vanished = A.R.faithful 60 _ _ (A.R.word-agrees 51 (5 ∷ 3 ∷ 1 ∷ []) u₅₁
        ∙ sym (W.G.+IdR _) ∙ W.R.cancels 5 ((5 ∷ 3 ∷ 1 ∷ []) ∷ []) refl
        ∙ sym (pres1 (snd (A.R.embed 60))))

  module On (span : Span) (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
    open From c
    module J = ProbeBeforeSeven.From U to-G using (D; f)
    private
      module V = Second.A.Over c e using (primary; u)
      module R₆₀ = StableFiberPullback.At.Range 40 f TowerProbeRange.source
        (isConnectedSubtr 43 13 connected) ℤ/2 60 (21 , refl) using (from-target)
      eq = fst (TowerProbeRange.In.e 60 (0 , refl))
      test : AbGroupHom (H target 60) (H (K 51) 60)
      test = coHomHom∙ 60 V.u

      P : Subspace (H target 60)
      P = kernelOf {V = H (K 51) 60} test

      abstract
        trivial : has P s₅
        trivial = SqRed⁺-natural 55 5 V.u ∣ h ∣₂
          ∙ cong (SqRed⁺ 55 5) (V.primary ∙ Second.base) ∙ vanished

        cancel : (x y : fst (H G 60)) → fst eq x ≡ fst eq y → x ≡ y
        cancel x y a = sym (retEq eq x) ∙ cong (invEq eq) a ∙ retEq eq y

        project : (m : fst (H G 60)) → coHomFun∙ 60 to-G m ≡ 0ₕ∙ 60 →
          coHomFun∙ 60 iv m ≡ 0ₕ∙ 60
        project m a = T.rec (squash₂ _ _) (λ { (z , t) →
          cong (coHomFun∙ 60 iv) (sym (cancel _ m (F.compose p equations z ∙ t)))
          ∙ F.compose iv equations z ∙ span P trivial z })
          (R₆₀.from-target (fst eq m) (F.compose p₀ p m ∙ a))

    abstract
      restrict : (z : fst (H Y 60)) → coHomFun∙ 60 J.f z ≡ 0ₕ∙ 60 →
        coHomFun∙ 60 fromᵥ z ≡ 0ₕ∙ 60
      restrict z a = sym (along-v z) ∙ project (coHomFun∙ 60 (q ∘∙ iG) z)
        (F.compose to-G (q ∘∙ iG) z ∙ F.homotopy _ (J.f ∘∙ l) (λ _ → refl) z
        ∙ sym (F.compose l J.f z) ∙ cong (coHomFun∙ 60 l) a ∙ pres1 (snd (coHomHom∙ 60 l)))
        where
        l : U →∙ J.D
        l = left-inclusion U E.I.Z

open import Cubical.Foundations.Pointed
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import AdamsTerms using (module At)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import ProbeCalibratedBasis using (Reading; Basis)
open import ProbeComparisonEntries using (ι)
open import SuspendedProjectiveClass using (K)
open import SteenrodOnClasses using (first-word)
open import TowerProbe using (G)
open import TowerProbeEquations using (module I; module C; module From)
import ProbeBeforeSeven
import TowerProbeComparison
import ProbeCalibrationAxes

import ProbeTargetSpan
import IntegralFirstSquare
import SingleEMBasis

private
  module A = At (K 46)
  module B = IntegralFirstSquare.Degree 44 using (reads; β)
  module J = SingleEMBasis.Window 50 9 (41 , refl) using (extend; generate)
  module R = ProbeCalibrationMatrix.With J.extend
  module Full = R.Complete (SingleEMBasis.Window.extend 45 14 (31 , refl)) J.generate
    (SingleEMBasis.Window.generate 52 7 (45 , refl)) (SingleEMBasis.Window.generate 58 1 (57 , refl))
    using (kernel)

  abstract
    reads : ∣ TowerProbeComparison.I.s ∘∙ B.β ∣₂ ≡ SqRed⁺ 46 1 (ι 46)
    reads = B.reads ∙ A.R.faithful 47 _ _
      (first-word {X = K 46} {n = 46} (ι 46) ∙ sym (A.R.square 46 1 (ι 46)))

open R public using (e₁; e₂; e₃; dual₁₁; dual₁₂; dual₁₃; dual₂₁; dual₂₂; dual₂₃; dual₃₁; dual₃₂; dual₃₃)

module On (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
  open From c
  private
    module V = ProbeCalibrationRestriction.On ProbeTargetSpan.span60 c e using (restrict)
    module L = ProbeCalibrationAxes.Integral.Over B.β reads U to-G using (restrict)

  abstract
    basis : Basis (ProbeBeforeSeven.From.f U to-G) e₁ e₂ e₃
    basis z p = Full.kernel z (V.restrict z p) (L.restrict z p)
