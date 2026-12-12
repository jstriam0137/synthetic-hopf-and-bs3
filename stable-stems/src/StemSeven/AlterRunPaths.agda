{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.AlterRunPaths where

-- Normalize the right endpoint of a Hopf construction. After
-- suspension, composition of the meridian loops becomes pointwise
-- multiplication. The two unit homotopies agree at the basepoint
-- up to a merely chosen path since the target is highly connected.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙; cong₂Funct; rUnit; lUnit)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected; ptSn)
open import Cubical.HITs.Join using (join; inl; inr; push)
open import Cubical.HITs.Susp using (north; south; merid; toSuspPointed)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
open import StemSeven.FamilyRunCore using (X; e; Raw; direct)

σ = fst (toSuspPointed (S₊∙ 7))
τ = fst (toSuspPointed (S₊∙ 8))
Y = typ (Ω (S₊∙ 9))
Z = join X X

private
  o = τ north
  t : o ≡ refl
  t = snd (toSuspPointed (S₊∙ 8))
  r : (w : Y) → w ≡ w ∙ o
  r w = rUnit w ∙ cong (w ∙_) (sym t)
  l : (w : Y) → w ≡ o ∙ w
  l w = lUnit w ∙ cong (_∙ w) (sym t)
  abstract
    coherence : T.∥ l o ≡ r o ∥₁
    coherence = Tr.rec T.squash₁ T.∣_∣₁ (fst
      (isConnectedPath 1 (isConnectedPath 2 (isConnectedPath 3
        (isConnectedSubtr 4 6 (sphereConnected 9)) _ _) _ _) (l o) (r o)))

  module Along (p : l o ≡ r o) where
    right : (b : o ≡ o) → PathP (λ i → r o i ≡ r o i) b (cong (o ∙_) b)
    right b = subst (λ h → PathP (λ i → h i ≡ h i) b (cong (o ∙_) b)) p
      (λ i j → l (b j) i)

    square : (a b : o ≡ o) → PathP (λ i → r o i ≡ r o i)
      (a ∙ b) (cong₂ _∙_ a b)
    square a b = (λ i → (λ j → r (a j) i) ∙ right b i)
      ▷ sym (cong₂Funct _∙_ a b)

    edge : (a b c : X) → σ c ≡ σ a ∙ σ b →
      PathP (λ i → r o i ≡ r o i) (cong τ (σ c))
        (cong₂ _∙_ (cong τ (σ a)) (cong τ (σ b)))
    edge a b c h = (cong (cong τ) h ∙ cong-∙ τ (σ a) (σ b))
      ◁ square (cong τ (σ a)) (cong τ (σ b))

  normal : Raw → Z → S₊ 8
  normal m (inl _) = north
  normal m (inr _) = north
  normal m (push x y i) = σ (m x y) i

  compare : (m : Raw) → direct m ≡ normal m
  compare m j (inl _) = north
  compare m j (inr _) = merid e (~ j)
  compare m j (push x y i) = compPath-filler (merid (m x y)) (sym (merid e)) j i

  module With (a b c : Raw) (h : (x y : X) → σ (c x y) ≡ σ (a x y) ∙ σ (b x y)) where
    square : l o ≡ r o → τ ∘ normal c ≡ (λ z → τ (normal a z) ∙ τ (normal b z))
    square p j (inl _) = r o j
    square p j (inr _) = r o j
    square p j (push x y i) = Along.edge p (a x y) (b x y) (c x y) (h x y) j i

abstract
  split : (a b c : Raw) → ((x y : X) → σ (c x y) ≡ σ (a x y) ∙ σ (b x y)) →
    T.∥ τ ∘ direct c ≡ (λ z → τ (direct a z) ∙ τ (direct b z)) ∥₁
  split a b c h = T.map (λ p → cong (τ ∘_) (compare c) ∙ With.square a b c h p
    ∙ sym (λ i z → τ (compare a i z) ∙ τ (compare b i z))) coherence

