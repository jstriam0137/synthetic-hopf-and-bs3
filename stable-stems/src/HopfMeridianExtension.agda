{-# OPTIONS --safe --cubical --guardedness #-}
module HopfMeridianExtension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; retEq; invEq)
open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt)
open import Cubical.Foundations.GroupoidLaws using (assoc; lCancel; lUnit; rUnit; rCancel)
open import Cubical.Foundations.Univalence using (ua-gluePt; ua→)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.HopfJoin as Hopf

private
  variable Y : Type₀
  variable c v w : Y

  close : (l : c ≡ v) (m : v ≡ w) {s : c ≡ w}
    → PathP (λ i → c ≡ m i) l s → l ∙ m ≡ s
  close {c = c} l = J (λ _ m → {s : _} → PathP (λ i → c ≡ m i) l s → l ∙ m ≡ s)
    (λ q → sym (rUnit l) ∙ q)

  fill-edge : (l : c ≡ v) (m : v ≡ w) {s : c ≡ w}
    → l ∙ m ≡ s → PathP (λ i → c ≡ m i) l s
  fill-edge {c = c} l = J (λ _ m → {s : _} → l ∙ m ≡ s → PathP (λ i → c ≡ m i) l s)
    (λ q → rUnit l ∙ q)

  cancel-first : (l : c ≡ v) (p q : v ≡ w) → l ∙ p ≡ l ∙ q → p ≡ q
  cancel-first {w = w} = J (λ v l → (p q : v ≡ w) → l ∙ p ≡ l ∙ q → p ≡ q)
    (λ p q h → lUnit p ∙ h ∙ sym (lUnit q))

  cancel-last : (l : c ≡ v) (m : v ≡ w) → (l ∙ m) ∙ sym m ≡ l
  cancel-last l m = sym (assoc l m (sym m)) ∙ cong (l ∙_) (rCancel m) ∙ sym (rUnit l)

module On (X∙ : Pointed₀) (μ : typ X∙ → typ X∙ → typ X∙)
  (left : (a : typ X∙) → μ (pt X∙) a ≡ a) (right : (a : typ X∙) → μ a (pt X∙) ≡ a)
  (conn : isConnected 2 (typ X∙)) where
  private
    X = typ X∙
    u = pt X∙
    module F = Hopf.Construction X∙ μ left right conn

  module For {A Y : Type₀} (total : Σ (S.Susp X) F.Family ≃ A) (p : S.Susp X → Y) where
    private
      h : A → S.Susp X
      h z = fst (invEq total z)

    Extension : Type₀
    Extension = Σ[ r ∈ (P.cofib h → Y) ] ((b : S.Susp X) → r (P.inr b) ≡ p b)

    mer : (a : X) → p S.north ≡ p S.south
    mer a = cong p (S.merid a)

    At : X → X → Type₀
    At a x = (mer x ∙ sym (mer u)) ∙ mer a ≡ mer (μ a x)

    Law : Type₀
    Law = (a x : X) → At a x

    left-axis : (x : X) → At u x
    left-axis x = sym (assoc (mer x) (sym (mer u)) (mer u)) ∙ cong (mer x ∙_) (lCancel (mer u))
      ∙ sym (rUnit (mer x)) ∙ cong mer (sym (left x))

    right-axis : (a : X) → At a u
    right-axis a = cong (_∙ mer a) (rCancel (mer u))
      ∙ sym (lUnit (mer a)) ∙ cong mer (sym (right a))

    extension→law : Extension → Law
    extension→law (r , bottom) a x = cancel-first (n u) _ _
      (assoc (n u) (mer x ∙ sym (mer u)) (mer a)
       ∙ cong (_∙ mer a) (assoc (n u) (mer x) (sym (mer u)) ∙ sym (north x))
       ∙ cross a x ∙ sym (south (μ a x)))
      where
      apex = r (P.inl tt)
      paths : (b : S.Susp X) (v : F.Family b) → apex ≡ p b
      paths b v = cong r (P.push z) ∙ bottom (h z)
        ∙ cong (λ w → p (fst w)) (retEq total (b , v))
        where z = fst total (b , v)
      n = paths S.north
      s = paths S.south
      cross : (b y : X) → n y ∙ mer b ≡ s (μ b y)
      cross b y = close (n y) (mer b)
        (λ i → paths (S.merid b i) (ua-gluePt (F.left b) i y))
      south : (y : X) → n u ∙ mer y ≡ s y
      south y = cross y u ∙ cong s (right y)
      north : (y : X) → n y ≡ (n u ∙ mer y) ∙ sym (mer u)
      north y = sym (cancel-last (n y) (mer u)) ∙ cong (_∙ sym (mer u))
        (cross u y ∙ cong s (left y) ∙ sym (south y))

    law→extension : Law → Extension
    law→extension law = r , (λ _ → refl)
      where
      n = λ x → mer x ∙ sym (mer u)
      paths : (b : S.Susp X) (v : F.Family b) → p S.north ≡ p b
      paths S.north = n
      paths S.south = mer
      paths (S.merid a i) = ua→ {e = F.left a}
        {B = λ j → p S.north ≡ p (S.merid a j)} {f₀ = n} {f₁ = mer}
        (λ x → fill-edge (n x) (mer a) (law a x)) i
      r : P.cofib h → Y
      r (P.inl _) = p S.north
      r (P.inr b) = p b
      r (P.push z i) = paths (h z) (snd (invEq total z)) i
