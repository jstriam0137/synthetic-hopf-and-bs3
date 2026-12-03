{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ColoredCobarWeightComponents where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.List.Base using (List)
open import Cubical.Data.Unit.Base using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.ColoredCobarWeight using (All)
open import HopfInvariantOne.Algebra.ColoredOrderedBlockComplex using (Cell)
open import HopfInvariantOne.Algebra.ColoredCobarVertexDegree using (vertices)
import HopfInvariantOne.Algebra.ColoredCobarWeight as Weight
import HopfInvariantOne.Algebra.ColoredCobarFiniteComparison as Comparison
import HopfInvariantOne.Algebra.ColoredCobarDegreeProjection as Degree

module At (A : Type₀) (weight : A → ℕ) (combine : A → A → List A)
  (preserves : ∀ a b → All (λ z → weight z ≡ weight a + weight b) (combine a b))
  (V : AbGroup ℓ-zero) (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd))
  (m : ℕ) where
  open AbGroupStr (V .snd) renaming (_+_ to _⊕_)
  open Comparison.At A combine V twice m
  module W = Weight.At A weight combine preserves V twice
  module E = Degree.At A combine V twice m
  open W using (wt; gate; gate-add; gate-zero)
  Select = ℕ → Bool

  cutC : Select → ∀ j n → Colored j n → Colored j n
  cutC s j zero tt = tt
  cutC s j (suc n) (f , fs) = (λ t x → gate (s (wt t)) (f t x)) , cutC s (suc j) n fs
  cutN : Select → ∀ j n → Normal j n → Normal j n
  cutN s j zero tt = tt
  cutN s j (suc n) (v , vs) = (λ t → gate (s (wt t)) (v t)) , cutN s (suc j) n vs
  private
    gate-block : ∀ {j} b (f : B.C m (suc j)) x → gate b (B.δ f x) ≡ B.δ (λ t → gate b (f t)) x
    gate-block false f x = sym (C.cocycle-constant 0g x) ∙ cong (λ h → B.δ h x) (funExt c-zero)
    gate-block true f x = refl
    gate-constant : ∀ {j} b v (x : Cell m (suc j)) → gate b (C.constant v x) ≡ C.constant (gate b v) x
    gate-constant false v x = sym (c-zero x)
    gate-constant true v x = refl

  include-cut : ∀ s j n v → cutC s j n (include j n v) ≡ include j n (cutN s j n v)
  include-cut s j zero tt = refl
  include-cut s j (suc n) (v , vs) = ΣPathP (funExt (λ t → funExt (gate-constant (s (wt t)) (v t))) , include-cut s (suc j) n vs)
  add-cut : ∀ s j n f g → cutC s j n (addC j n f g) ≡ addC j n (cutC s j n f) (cutC s j n g)
  add-cut s j zero tt tt = refl
  add-cut s j (suc n) (f , fs) (g , gs) = ΣPathP
    (funExt (λ t → funExt (λ x → gate-add (s (wt t)) (f t x) (g t x))) , add-cut s (suc j) n fs gs)
  dc-cut : ∀ s j n u c → cutC s j n (dC j n u c) ≡ dC j n (λ t x → gate (s (wt t)) (u t x)) (cutC s j n c)
  dc-cut s j zero u tt = refl
  dc-cut s j (suc n) u (f , fs) = ΣPathP (funExt (λ t → funExt (λ x → gate-add (s (wt t)) (u t x) (B.δ (f t) x)
    ∙ cong (gate (s (wt t)) (u t x) ⊕_) (gate-block (s (wt t)) (f t) x)))
    , dc-cut s (suc j) n (Q.c-step f) fs ∙ cong (λ a → dC (suc j) n a (cutC s (suc j) n fs))
      (funExt (λ ts → funExt (W.color s f ts))))
  dn-cut : ∀ s j n u v → cutN s j n (dN j n u v) ≡ dN j n (λ t → gate (s (wt t)) (u t)) (cutN s j n v)
  dn-cut s j zero u tt = refl
  dn-cut s j (suc n) u (v , vs) = ΣPathP (refl , dn-cut s (suc j) n (Q.n-step v) vs
    ∙ cong (λ a → dN (suc j) n a (cutN s (suc j) n vs)) (funExt (W.norm s v)))
  δ-cut : ∀ s c → cutC s zero m (dC zero m (λ _ _ → 0g) c) ≡ dC zero m (λ _ _ → 0g) (cutC s zero m c)
  δ-cut s c = dc-cut s zero m (λ _ _ → 0g) c ∙ cong (λ a → dC zero m a (cutC s zero m c))
    (funExt (λ t → funExt (λ x → gate-zero (s (wt t)))))
  ∂-cut : ∀ s v → cutN s zero m (dN zero m (λ _ → 0g) v) ≡ dN zero m (λ _ → 0g) (cutN s zero m v)
  ∂-cut s v = dn-cut s zero m (λ _ → 0g) v ∙ cong (λ a → dN zero m a (cutN s zero m v)) (funExt (λ t → gate-zero (s (wt t))))
  nz-cut : ∀ s j n → cutN s j n (nz j n) ≡ nz j n
  nz-cut s j zero = refl
  nz-cut s j (suc n) = ΣPathP (funExt (λ t → gate-zero (s (wt t))) , nz-cut s (suc j) n)

  private
    commute : ∀ d w x → E.gate d (gate w x) ≡ gate w (E.gate d x)
    commute false false x = refl
    commute false true x = refl
    commute true w x = refl
    idem : ∀ w x → gate w (gate w x) ≡ gate w x
    idem false x = refl
    idem true x = refl
  commuteC : ∀ d w j n c → E.selectC d j n (cutC w j n c) ≡ cutC w j n (E.selectC d j n c)
  commuteC d w j zero tt = refl
  commuteC d w j (suc n) (f , fs) = ΣPathP (funExt (λ t → funExt (λ x → commute (d (vertices x)) (w (wt t)) (f t x))) , commuteC d w (suc j) n fs)
  commuteN : ∀ d w j n v → E.selectN d j n (cutN w j n v) ≡ cutN w j n (E.selectN d j n v)
  commuteN d w j zero tt = refl
  commuteN d w j (suc n) (v , vs) = ΣPathP (funExt (λ t → commute (d (suc j)) (w (wt t)) (v t)) , commuteN d w (suc j) n vs)
  idemC : ∀ w j n c → cutC w j n (cutC w j n c) ≡ cutC w j n c
  idemC w j zero tt = refl
  idemC w j (suc n) (f , fs) = ΣPathP (funExt (λ t → funExt (λ x → idem (w (wt t)) (f t x))) , idemC w (suc j) n fs)
  idemN : ∀ w j n v → cutN w j n (cutN w j n v) ≡ cutN w j n v
  idemN w j zero tt = refl
  idemN w j (suc n) (v , vs) = ΣPathP (funExt (λ t → idem (w (wt t)) (v t)) , idemN w (suc j) n vs)
