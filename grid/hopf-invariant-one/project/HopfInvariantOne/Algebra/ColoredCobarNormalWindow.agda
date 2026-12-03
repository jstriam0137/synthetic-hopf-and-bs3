{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ColoredCobarNormalWindow where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _≡ᵇ_)
open import Cubical.Data.Nat.Properties using (isSetℕ)
open import Cubical.Data.Bool using (Bool; true; false; isSetBool)
open import Cubical.Data.List.Base using (List)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop; ΣPathP)
import Cubical.Data.Vec.Base as Vec
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupEquiv)
open import HopfInvariantOne.Algebra.ColoredCobarWeight using (All)
open import HopfInvariantOne.Algebra.ColoredCobarBundledRows using (In; first; later; unique)
open import HopfInvariantOne.Algebra.ColoredCobarWeightIndices using (eq-nat; nat-eq)
import HopfInvariantOne.Algebra.ColoredCobarNormalRows as Rows
import HopfInvariantOne.Algebra.ColoredCobarBundledOperators as Op
import HopfInvariantOne.Algebra.FiniteCochainSupportedFunctions as Support
import HopfInvariantOne.Algebra.FiniteCochainBiweight as Bi

module At (A : Type₀) (weight : A → ℕ) (combine : A → A → List A)
  (preserves : ∀ a b → All (λ z → weight z ≡ weight a + weight b) (combine a b)) (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) (m k : ℕ) (d w : ℕ → Bool)
  (exact : ∀ r → d (suc r) ≡ (r ≡ᵇ k)) where
  module O = Op.At A weight combine preserves V twice m
  module R = Rows.At A combine V twice m
  module K = O.K
  module F = R.F
  module S = Support.At R.Index V (λ z → d (suc (z .fst))) (λ z → w (K.W.W.wt (z .snd .snd)))
  module Fixed = Bi.Fixed O.P (O.degreeN d) (O.weightN w)
  private
    natural : ∀ {j l} (e : j ≡ l) (f : ∀ j → F.Q.N j → F.Q.N j) x → subst F.Q.N e (f j x) ≡ f l (subst F.Q.N e x)
    natural {j} e f x = J (λ l p → subst F.Q.N p (f j x) ≡ f l (subst F.Q.N p x))
      (substRefl {B = F.Q.N} _ ∙ sym (cong (f j) (substRefl {B = F.Q.N} x))) e
    same-d : ∀ b x → K.D.gate b x ≡ S.gate b x
    same-d false x = refl
    same-d true x = refl
    same-w : ∀ b x → K.W.W.gate b x ≡ S.gate b x
    same-w false x = refl
    same-w true x = refl
    degree : ∀ {j n r} (c : F.Normal j n) (i : In j n r) ts → R.at (K.D.selectN d j n c) i ts ≡ S.gate (d (suc r)) (R.at c i ts)
    degree (v , vs) (first e) ts = cong (λ f → f ts) (natural e (λ j u as → K.D.gate (d (suc j)) (u as)) v) ∙ same-d _ _
    degree (v , vs) (later i) ts = degree vs i ts
    weighted : ∀ {j n r} (c : F.Normal j n) (i : In j n r) ts → R.at (K.W.cutN w j n c) i ts ≡ S.gate (w (K.W.W.wt ts)) (R.at c i ts)
    weighted (v , vs) (first e) ts = cong (λ f → f ts) (natural e (λ j u as → K.W.W.gate (w (K.W.W.wt as)) (u as)) v) ∙ same-w _ _
    weighted (v , vs) (later i) ts = weighted vs i ts
  reads-weight : ∀ c (i : In zero m k) ts → R.at (O.weightN w .fst c) i ts ≡ S.gate (w (K.W.W.wt ts)) (R.at c i ts)
  reads-weight c i ts = weighted c i ts
  module Chart = S.Coordinates O.P R.rows (O.degreeN d) (O.weightN w)
    (λ c z → degree c (z .snd .fst) (z .snd .snd)) (λ c z → weighted c (z .snd .fst) (z .snd .snd))
  Terms : ℕ → Type₀
  Terms r = Σ[ ts ∈ Vec.Vec A r ] w (K.W.W.wt ts) ≡ true
  Term = ΠAbGroup {X = Terms k} (λ _ → V)
  -- A range proof is needed only for words of the specified weight.
  module Room (present : Terms k → In zero m k) where
    private
      AtLength : ℕ → Type₀
      AtLength r = In zero m r × Terms r
      Entries = Σ[ r ∈ ℕ ] (r ≡ k) × AtLength r
      iso₁ : Iso S.Index Entries
      Iso.fun iso₁ ((r , i , ts) , e , a) = r , eq-nat (sym (exact r) ∙ e) , i , ts , a
      Iso.inv iso₁ (r , e , i , ts , a) = (r , i , ts) , (exact r ∙ nat-eq e) , a
      Iso.sec iso₁ (r , e , i , ts , a) = cong (r ,_) (ΣPathP (isSetℕ _ _ _ e , refl))
      Iso.ret iso₁ z = Σ≡Prop (λ _ → isProp× (isSetBool _ _) (isSetBool _ _)) refl
      iso₂ : Iso Entries (AtLength k)
      Iso.fun iso₂ (r , e , z) = subst AtLength e z
      Iso.inv iso₂ z = k , refl , z
      Iso.sec iso₂ = substRefl {B = AtLength}
      Iso.ret iso₂ (r , e , z) i = e (~ i) , (λ j → e (~ i ∨ j)) , subst-filler AtLength e z (~ i)
      iso₃ : Iso (AtLength k) (Terms k)
      iso₃ = iso snd (λ x → present x , x) (λ _ → refl) (λ z → ΣPathP (unique (present (z .snd)) (z .fst) , refl))
      labels = compIso (compIso iso₁ iso₂) iso₃
      reindex : AbGroupEquiv S.Term Term
      reindex .fst = isoToEquiv (iso (λ f v → f (Iso.inv labels v)) (λ g z → g (Iso.fun labels z))
        (λ g → funExt (λ v → cong g (Iso.sec labels v))) (λ f → funExt (λ z → cong f (Iso.ret labels z))))
      reindex .snd = makeIsGroupHom (λ _ _ → refl)
    row : AbGroupEquiv Fixed.group Term
    row = compGroupEquiv Chart.equivalence reindex
    on-word : ∀ u z → row .fst .fst u z ≡ R.at (u .fst) (present z) (z .fst)
    on-word u z = refl
