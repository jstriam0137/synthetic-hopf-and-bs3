{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectiveTripleIndex where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order hiding (eq; lt)
open import Cubical.Data.Bool using (Bool; true; false; _and_; Bool→Type; true≢false)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
import Cubical.Data.FinData.Properties as FP
open import HopfInvariantOne.Algebra.Degree32ProjectiveProbeTable using (Exponents; match-exponents)
import HopfInvariantOne.Geometry.ProjectiveCupDegrees as Slots
module J = Slots.At

total : Exponents → ℕ
total (a , b , c) = (c + b) + a

private
  hold : ∀ b → Bool→Type b → b ≡ true
  hold true _ = refl
  both : ∀ a b → a and b ≡ true → (a ≡ true) × (b ≡ true)
  both true b e = refl , e
  both false b e = Empty.rec (true≢false (sym e))
  bit-to-nat : ∀ x y → (x ≡ᵇ y) ≡ true → x ≡ y
  bit-to-nat x y e = ≡ᵇ→≡ (subst Bool→Type (sym e) tt)
  nat-bit : ∀ x → (x ≡ᵇ x) ≡ true
  nat-bit x = hold _ (≡→≡ᵇ {m = x} refl)
  false-bit : ∀ b → (b ≡ true → Empty.⊥) → b ≡ false
  false-bit false bad = refl
  false-bit true bad = Empty.rec (bad refl)

match-equal : ∀ e f → e ≡ f → match-exponents e f ≡ true
match-equal (a , b , c) f p = J (λ f _ → match-exponents (a , b , c) f ≡ true)
  (λ t → nat-bit a t and (nat-bit b t and nat-bit c t)) p

match-reflects : ∀ e f → match-exponents e f ≡ true → e ≡ f
match-reflects (a , b , c) (u , v , w) hit = cong₂ _,_ (bit-to-nat a u (p .fst))
  (cong₂ _,_ (bit-to-nat b v (q .fst)) (bit-to-nat c w (q .snd)))
  where
  p = both (a ≡ᵇ u) ((b ≡ᵇ v) and (c ≡ᵇ w)) hit
  q = both (b ≡ᵇ v) (c ≡ᵇ w) (p .snd)
match-other : ∀ e f → (e ≡ f → Empty.⊥) → match-exponents e f ≡ false
match-other e f bad = false-bit _ (λ h → bad (match-reflects e f h))

module At (d : ℕ) where
  Index = Σ[ j ∈ J.Labels d ] J.Labels (J.p d j)
  exponents : Index → Exponents
  exponents (j , k) = J.q d j , J.q (J.p d j) k , J.p (J.p d j) k
  private
    sum-degree : ∀ n i → J.p n i + J.q n i ≡ n
    sum-degree n i = sym (PlusBis.+'≡+ (J.p n i) (J.q n i)) ∙ J.degree n i
  degree : ∀ i → total (exponents i) ≡ d
  degree (j , k) = cong (_+ J.q d j) (sum-degree (J.p d j) k) ∙ sum-degree d j

  module Locate (a b c : ℕ) (p : (c + b) + a ≡ d) where
    private
      lower : c + b ≤ d
      lower = subst (c + b ≤_) p ≤SumLeft
    j = J.at d (c + b) lower
    outer : J.p d j ≡ c + b
    outer = J.located d (c + b) lower
    private
      smaller : c ≤ J.p d j
      smaller = subst (c ≤_) (sym outer) ≤SumLeft
    k = J.at (J.p d j) c smaller
    inner : J.p (J.p d j) k ≡ c
    inner = J.located (J.p d j) c smaller
    index : Index
    index = j , k
    axes : exponents index ≡ (a , b , c)
    axes = cong₂ _,_ (cong₂ _∸_ (sym p) outer ∙ ∸+ a (c + b))
      (cong₂ _,_ (cong₂ _∸_ outer inner ∙ ∸+ b c) inner)

  locate : ∀ e → total e ≡ d → Index
  locate (a , b , c) = Locate.index a b c
  located : ∀ e p → exponents (locate e p) ≡ e
  located (a , b , c) = Locate.axes a b c

  private
    last-reindex : ∀ j j' (p : j ≡ j') k → J.p (J.p d j') (subst (λ t → J.Labels (J.p d t)) p k) ≡ J.p (J.p d j) k
    last-reindex j j′ p = J (λ j' p → ∀ k → J.p (J.p d j') (subst (λ t → J.Labels (J.p d t)) p k) ≡ J.p (J.p d j) k)
      (λ k → cong (J.p (J.p d j)) (transportRefl k)) p
  injective : ∀ i h → exponents i ≡ exponents h → i ≡ h
  injective (j , k) (j' , k') e = ΣPathP (outer , toPathP (FP.inj-toℕ
    (last-reindex j j' outer k ∙ cong (λ t → t .snd .snd) e)))
    where
    outer : j ≡ j'
    outer = FP.inj-toℕ (sym (sum-degree (J.p d j) k) ∙ cong (λ t → t .snd .snd + t .snd .fst) e ∙ sum-degree (J.p d j') k')

  recovered : ∀ i → locate (exponents i) (degree i) ≡ i
  recovered i = injective _ i (located (exponents i) (degree i))
  matches : ∀ i j → match-exponents (exponents i) (exponents j) ≡ true → i ≡ j
  matches i j e = injective i j (match-reflects _ _ e)
  enumeration : Iso Index (Σ[ e ∈ Exponents ] total e ≡ d)
  Iso.fun enumeration i = exponents i , degree i
  Iso.inv enumeration (e , p) = locate e p
  Iso.ret enumeration = recovered
  Iso.sec enumeration (e , p) = Σ≡Prop (λ _ → isSetℕ _ _) (located e p)
