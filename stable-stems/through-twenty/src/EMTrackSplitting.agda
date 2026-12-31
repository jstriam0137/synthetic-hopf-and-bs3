{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EMTrackSplitting where

-- Separate a comparison when two summands agree at the first
-- endpoint and both contract at the other. The common endpoint
-- only has to contract on the space where the formula is used.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (lUnitₖ; rUnitₖ; assocₖ)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (+ₖ≡id-ℤ/2)
open import PointwiseAdem using (add)

import EMTrackClass
import SqFreeLoops

module Over (k : ℕ) where
  private module D = EMTrackClass.At ℤ/2 k using (B; combine; n; same; suffix; δ)
  open D using (B; n)
  plus = add (suc n)
  join : {x y z : B} → x ≡ z → y ≡ z → plus x y ≡ 0ₖ (suc n)
  join {z = z} p q = cong₂ plus p q ∙ +ₖ≡id-ℤ/2 (suc n) z

  abstract
    total : {a b c d : B} (p p′ : a ≡ b) (q q′ : c ≡ d) →
      D.δ (cong₂ (add (suc n)) p q) (cong₂ (add (suc n)) p′ q′) ≡
        add n (D.δ p p′) (D.δ q q′)
    total {a} {b} {c} {d} p p′ q q′ = cong (SqFreeLoops.L.val n)
      (sym (cong-∙ plus₀ (sym t) t′))
      ∙ SqFreeLoops.L.plus n (cong fst (sym t ∙ t′)) (cong snd (sym t ∙ t′))
      ∙ cong₂ (add n) (cong (SqFreeLoops.L.val n) (cong-∙ fst (sym t) t′))
                      (cong (SqFreeLoops.L.val n) (cong-∙ snd (sym t) t′))
      where
      plus₀ : B × B → B
      plus₀ w = add (suc n) (fst w) (snd w)
      t t′ : Path (B × B) (a , c) (b , d)
      t i = p i , q i
      t′ i = p′ i , q′ i

    changed : {x y z t : B} (p : x ≡ z) (q : y ≡ z) (l : z ≡ t) →
      join p q ≡ join (p ∙ l) (q ∙ l)
    changed {z = z} p q = J (λ t l → join p q ≡ join (p ∙ l) (q ∙ l))
      (cong₂ join (rUnit p) (rUnit q))

    through : {x y u v z : B} (s : x ≡ u) (t : y ≡ v) (p : u ≡ z) (q : v ≡ z) →
      cong₂ plus s t ∙ join p q ≡ join (s ∙ p) (t ∙ q)
    through {x} {y} {u} {v} {z} s t p q = assoc _ _ _
      ∙ cong (_∙ +ₖ≡id-ℤ/2 (suc n) z) (sym (cong-∙ plus₀ h j)
        ∙ cong₂ (λ (s : x ≡ z) (t : y ≡ z) → cong₂ plus s t) (cong-∙ fst h j) (cong-∙ snd h j))
      where
      plus₀ : B × B → B
      plus₀ t = plus (fst t) (snd t)
      h : Path (B × B) (x , y) (u , v)
      h i = s i , t i
      j : Path (B × B) (u , v) (z , z)
      j i = p i , q i

    split : {x y u v z t : B} (p : x ≡ z) (q : y ≡ z) (r : u ≡ t) (s : v ≡ t)
      (a : x ≡ u) (b : y ≡ v) (l : z ≡ t) →
      D.δ (join p q) (cong₂ plus a b ∙ join r s) ≡
      add n (D.δ (p ∙ l) (a ∙ r)) (D.δ (q ∙ l) (b ∙ s))
    split {t = t} p q r s a b l = cong₂ D.δ (changed p q l) (through a b r s)
      ∙ D.suffix _ _ (+ₖ≡id-ℤ/2 (suc n) t) ∙ total (p ∙ l) (a ∙ r) (q ∙ l) (b ∙ s)

    reverse : {x y : B} (p q : x ≡ y) → D.δ p q ≡ D.δ q p
    reverse p q = sym (rUnitₖ n _) ∙ cong (add n (D.δ p q))
      (sym (+ₖ≡id-ℤ/2 n (D.δ q p))) ∙ assocₖ n _ _ _
      ∙ cong (λ z → add n z (D.δ q p)) (sym (D.combine p q p) ∙ D.same p)
      ∙ lUnitₖ n _
