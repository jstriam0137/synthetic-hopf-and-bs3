{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ColoredCobarDegreeProjection where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Unit.Base using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.List.Base using (List)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfInvariantOne.Algebra.ColoredOrderedBlockComplex using (Cell; no-colors; skip; end; more)
open import HopfInvariantOne.Algebra.ColoredCobarVertexDegree using (vertices)
import HopfInvariantOne.Algebra.ColoredCobarVertexDegree as Degree
import HopfInvariantOne.Algebra.ColoredCobarFiniteComparison as Comparison

-- A selector takes any set of vertex counts, such as a single
-- cohomological degree plus one, without enumerating colors.
module At (A : Type₀) (combine : A → A → List A) (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) (m : ℕ) where
  open AbGroupStr (V .snd) using (0g; _+_; +IdL)
  open Comparison.At A combine V twice m
  module L = Degree.At A combine V twice

  gate : Bool → V .fst → V .fst
  gate false x = 0g
  gate true x = x
  Select = ℕ → Bool
  selectC : Select → ∀ j n → Colored j n → Colored j n
  selectC s j zero tt = tt
  selectC s j (suc n) (f , fs) = (λ t x → gate (s (vertices x)) (f t x)) , selectC s (suc j) n fs
  selectN : Select → ∀ j n → Normal j n → Normal j n
  selectN s j zero tt = tt
  selectN s j (suc n) (v , vs) = (λ t → gate (s (suc j)) (v t)) , selectN s (suc j) n vs
  up : Select → Select
  up s zero = false
  up s (suc j) = s j
  down : Select → Select
  down s j = s (suc j)

  private
    gate-zero : ∀ s → gate s 0g ≡ 0g
    gate-zero false = refl
    gate-zero true = refl
    gate-add : ∀ s x y → gate s (x + y) ≡ gate s x + gate s y
    gate-add false x y = sym (+IdL 0g)
    gate-add true x y = refl
    gate-block : ∀ {j} (f : B.C m (suc j)) sw x → B.δ (λ t → gate sw (f t)) x ≡ gate sw (B.δ f x)
    gate-block f false x = cong (λ u → B.δ u x) (funExt constant-0) ∙ C.cocycle-constant 0g x
      where
      constant-0 : ∀ {h k} (u : Cell h k) → 0g ≡ C.constant 0g u
      constant-0 no-colors = refl
      constant-0 (skip u) = constant-0 u
      constant-0 (end u) = constant-0 u
      constant-0 (more u) = refl
    gate-block f true x = refl
    gate-coupling : ∀ {j} (f : Q.W m j) sw ts x → Q.c-step (λ t u → gate sw (f t u)) ts x ≡ gate sw (Q.c-step f ts x)
    gate-coupling {j} f false ts x = cong (λ u → u .fst x) (funExt⁻ (IsGroupHom.pres1 (Q.coupling m j .snd)) ts)
    gate-coupling f true ts x = refl
    gate-normal : ∀ {j} (v : Q.N j) sw t → Q.n-step (λ u → gate sw (v u)) t ≡ gate sw (Q.n-step v t)
    gate-normal {j} v false t = cong snd (funExt⁻ (IsGroupHom.pres1 (Q.coupling m j .snd)) t)
    gate-normal v true t = refl

    select-block : ∀ {j} s (f : B.C m (suc j)) x
      → gate (s (vertices x)) (B.δ f x) ≡ B.δ (λ t → gate (down s (vertices t)) (f t)) x
    select-block s f x = sym (gate-block f (s (vertices x)) x) ∙ L.block-degree
      (λ t → gate (s (vertices x)) (f t)) (λ t → gate (down s (vertices t)) (f t)) x
      (λ t p → cong (λ n → gate (s n) (f t)) (sym p))
    select-coupling : ∀ {j} s (f : Q.W m j) ts x
      → gate (s (vertices x)) (Q.c-step f ts x) ≡ Q.c-step (λ v t → gate (down s (vertices t)) (f v t)) ts x
    select-coupling s f ts x = sym (gate-coupling f (s (vertices x)) ts x) ∙ L.coupling-degree
      (λ v t → gate (s (vertices x)) (f v t)) (λ v t → gate (down s (vertices t)) (f v t)) ts x
      (λ v t p → cong (λ n → gate (s n) (f v t)) (sym p))

    inc-gate : ∀ {h k} s v (x : Cell h k) → gate (s (vertices x)) (C.constant v x) ≡ C.constant (gate (s k) v) x
    inc-gate s v no-colors = refl
    inc-gate s v (skip x) = inc-gate s v x
    inc-gate s v (end x) = inc-gate (down s) v x
    inc-gate s v (more x) = gate-zero (s (suc (vertices x)))

  inclusion : ∀ s j n v → selectC s j n (include j n v) ≡ include j n (selectN s j n v)
  inclusion s j zero tt = refl
  inclusion s j (suc n) (v , vs) = ΣPathP (funExt (λ t → funExt (inc-gate s (v t))) , inclusion s (suc j) n vs)
  addition : ∀ s j n f g → selectC s j n (addC j n f g) ≡ addC j n (selectC s j n f) (selectC s j n g)
  addition s j zero tt tt = refl
  addition s j (suc n) (f , fs) (g , gs) = ΣPathP (funExt (λ t → funExt (λ x → gate-add (s (vertices x)) (f t x) (g t x))) , addition s (suc j) n fs gs)

  color-boundary : ∀ s j n u c → selectC s j n (dC j n u c)
    ≡ dC j n (λ t x → gate (s (vertices x)) (u t x)) (selectC (down s) j n c)
  color-boundary s j zero u tt = refl
  color-boundary s j (suc n) u (f , fs) = ΣPathP
    (funExt (λ t → funExt (λ x → gate-add (s (vertices x)) (u t x) (B.δ (f t) x)
      ∙ cong (gate (s (vertices x)) (u t x) +_) (select-block s (f t) x)))
    , color-boundary s (suc j) n (Q.c-step f) fs ∙ cong (λ a → dC (suc j) n a (selectC (down s) (suc j) n fs))
      (funExt (λ ts → funExt (select-coupling s f ts))))

  normal-boundary : ∀ s j n u v → selectN s j n (dN j n u v)
    ≡ dN j n (λ t → gate (s (suc j)) (u t)) (selectN (down s) j n v)
  normal-boundary s j zero u tt = refl
  normal-boundary s j (suc n) u (v , vs) = ΣPathP (refl , normal-boundary s (suc j) n (Q.n-step v) vs
    ∙ cong (λ a → dN (suc j) n a (selectN (down s) (suc j) n vs))
      (funExt (λ t → sym (gate-normal v (s (suc (suc j))) t))))

  zeroC : ∀ s j n → selectC s j n (cz j n) ≡ cz j n
  zeroC s j zero = refl
  zeroC s j (suc n) = ΣPathP (funExt (λ t → funExt (λ x → gate-zero (s (vertices x)))) , zeroC s (suc j) n)
  zeroN : ∀ s j n → selectN s j n (nz j n) ≡ nz j n
  zeroN s j zero = refl
  zeroN s j (suc n) = ΣPathP (funExt (λ t → gate-zero (s (suc j))) , zeroN s (suc j) n)
  δ-select : ∀ s c → selectC s zero m (dC zero m (λ _ _ → 0g) c) ≡ dC zero m (λ _ _ → 0g) (selectC (down s) zero m c)
  δ-select s c = color-boundary s zero m (λ _ _ → 0g) c ∙ cong (λ a → dC zero m a (selectC (down s) zero m c))
    (funExt (λ t → funExt (λ x → gate-zero (s (vertices x)))))
  ∂-select : ∀ s v → selectN s zero m (dN zero m (λ _ → 0g) v) ≡ dN zero m (λ _ → 0g) (selectN (down s) zero m v)
  ∂-select s v = normal-boundary s zero m (λ _ → 0g) v ∙ cong (λ a → dN zero m a (selectN (down s) zero m v))
    (funExt (λ t → gate-zero (s 1)))
