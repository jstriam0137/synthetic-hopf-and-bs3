{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreBoundary where

-- A direct calculation on the meridian of a coextension. A coherent
-- lift across the second rim kills the Moore composite when the
-- two indeterminacy groups vanish.
open import Cubical.Foundations.Prelude hiding (lift; fill)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Susp using (north; south; merid; suspFun)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import StemSeven.ThirdExtension using (d3; degree)
open import StemSeven.ThirdMap using (null; step)
open import StemSeven.ThirdCoextension using (projection)
open import StemSeven.FixedThird using (M; α; Coextension)
open import StemSeven.EtaPre using (module With)

top : typ M
top = P.inl tt
edge : S₊ 5 → typ M
edge = P.inr
radial : (x : S₊ 5) → top ≡ edge (fst d3 x)
radial = P.push

Constant : {A B : Type₀} → (A → B) → Type₀
Constant {A} {B} f = Σ[ c ∈ B ] ((x : A) → f x ≡ c)

Short : ℕ → Type₀ → Type₀
Short n B = {v w : B} → (f : S₊ n → v ≡ w) → T.∥ Constant f ∥₁

module Rim (a : S₊∙ 8 →∙ S₊∙ 5) (rep : ST.∣ a ∣₂ ≡ fst α)
  (d : (b : S₊ 8) → fst d3 (fst a b) ≡ ptSn 5) where

  y : S₊∙ 9 →∙ M
  fst y north = top
  fst y south = edge (ptSn 5)
  fst y (merid b i) = (radial (fst a b) ∙ cong edge (d b)) i
  snd y = refl

  private
    straight : projection d3 ∘∙ y ≡ With.straight a
    straight = ΣPathP (funExt h , sym (rUnit refl))
      where
      h : (z : S₊ 9) → fst (projection d3) (fst y z) ≡ suspFun (fst a) z
      h north = refl
      h south = refl
      h (merid b i) j = (cong-∙ (fst (projection d3)) (radial (fst a b)) (cong edge (d b))
        ∙ sym (rUnit (merid (fst a b)))) j i

  coextension : Coextension
  coextension = y , cong ST.∣_∣₂ (straight ∙ With.to-normal a) ∙ cong (fst step) rep

  private
    module Paths {K V : Type₀} (p : K → V) (o : V) where
      F = Σ[ k ∈ K ] o ≡ p k

      carry : (s : F) {k : K} → fst s ≡ k → o ≡ p k
      carry s e = snd s ∙ cong p e

      change : (s t : F) (e : s ≡ t) {k : K} (l : fst s ≡ k) →
        carry s l ≡ carry t (sym (cong fst e) ∙ l)
      change s t e l = cong (carry s) (lUnit l)
        ∙ (λ i → carry (e i) ((λ j → fst (e (i ∧ ~ j))) ∙ l))

    follow : {V : Type₀} {o : V} (f g : S₊ 5 → V) (e : (x : S₊ 5) → f x ≡ g x)
      {x y : S₊ 5} (s : o ≡ f x) (t : x ≡ y) →
      (s ∙ cong f t) ∙ e y ≡ (s ∙ e x) ∙ cong g t
    follow f g e {x} s = J (λ y t → (s ∙ cong f t) ∙ e y ≡ (s ∙ e x) ∙ cong g t)
      (cong (_∙ e x) (sym (rUnit s)) ∙ rUnit (s ∙ e x))

    remove : {V : Type₀} {o x w : V} (s : o ≡ x) (t : x ≡ w) →
      s ∙ t ∙ sym t ≡ s
    remove s t = cong (s ∙_) (rCancel t) ∙ sym (rUnit s)

  module Test {K V : Type₀} (shortK : Short 8 K) (shortV : Short 5 V)
    (p : K → V) (u : S₊ 5 → K) (h : typ M → V)
    (match : (x : S₊ 5) → h (edge x) ≡ p (u x))
    (z : S₊ 5 → Σ[ k ∈ K ] h top ≡ p k) (over : (x : S₊ 5) → fst (z x) ≡ u (fst d3 x))
    (end : Constant (z ∘ fst a)) where
    private
      module Pth = Paths p (h top)
      open Pth using (carry; change)
      b₀ = ptSn 5
      first : (x : S₊ 5) → h top ≡ p (u (fst d3 x))
      first x = cong h (radial x) ∙ match (fst d3 x)
      lift : (x : S₊ 5) → h top ≡ p (u (fst d3 x))
      lift x = carry (z x) (over x)
      defect : S₊ 5 → h top ≡ h top
      defect x = first x ∙ sym (lift x)

      distance : S₊ 8 → fst (fst end) ≡ u b₀
      distance b = sym (cong fst (snd end b)) ∙ (over (fst a b) ∙ cong u (d b))

      finish : (b : S₊ 8) → lift (fst a b) ∙ cong (p ∘ u) (d b) ≡ carry (fst end) (distance b)
      finish b = sym (assoc (snd (z x)) (cong p (over x)) (cong (p ∘ u) (d b)))
        ∙ cong (snd (z x) ∙_) (sym (cong-∙ p (over x) (cong u (d b))))
        ∙ change (z x) (fst end) (snd end b) (over x ∙ cong u (d b))
        where x = fst a b

      close : Constant defect → Constant distance → Constant (h ∘ fst y)
      close (r , eq) (s , cmp) = h top , contraction
        where
        tip = (r ∙ carry (fst end) s) ∙ sym (match b₀)
        law : (b : S₊ 8) → cong (h ∘ fst y) (merid b) ≡ tip
        law b = sym (remove t (match b₀)) ∙ assoc t (match b₀) (sym (match b₀))
          ∙ cong (_∙ sym (match b₀))
            (cong (_∙ match b₀) (cong-∙ h (radial x) (cong edge (d b)))
            ∙ follow (h ∘ edge) (p ∘ u) match (cong h (radial x)) (d b)
            ∙ cong (_∙ cong (p ∘ u) (d b)) adjusted
            ∙ sym (assoc r (lift x) (cong (p ∘ u) (d b)))
            ∙ cong (r ∙_) (finish b ∙ cong (carry (fst end)) (cmp b)))
          where
          x = fst a b
          t = cong (h ∘ fst y) (merid b)
          adjusted : first x ≡ r ∙ lift x
          adjusted = rUnit (first x) ∙ cong (first x ∙_) (sym (lCancel (lift x)))
            ∙ assoc (first x) (sym (lift x)) (lift x) ∙ cong (_∙ lift x) (eq x)

        fold : S₊ 9 → V
        fold north = h top
        fold south = h (edge b₀)
        fold (merid _ i) = tip i
        to-fold : (v : S₊ 9) → h (fst y v) ≡ fold v
        to-fold north = refl
        to-fold south = refl
        to-fold (merid b i) j = law b j i
        from-fold : (v : S₊ 9) → fold v ≡ h top
        from-fold north = refl
        from-fold south = sym tip
        from-fold (merid _ i) j = tip (i ∧ ~ j)
        contraction : (v : S₊ 9) → h (fst y v) ≡ h top
        contraction v = to-fold v ∙ from-fold v

    abstract
      zero : T.∥ Constant (h ∘ fst y) ∥₁
      zero = T.map2 close (shortV defect) (shortK distance)

abstract
  fill : (a : S₊∙ 8 →∙ S₊∙ 5) → ST.∣ a ∣₂ ≡ fst α →
    T.∥ ((b : S₊ 8) → fst d3 (fst a b) ≡ ptSn 5) ∥₁
  fill a rep = T.map (λ q b i → fst (q i) b)
    (Iso.fun (ST.PathIdTrunc₀Iso {a = d3 ∘∙ a} {b = const∙ _ _})
      (null d3 (pos 3 , refl , degree) ST.∣ a ∣₂
        (subst (λ x → pos 3 ℤ[ StemSeven.ThirdMap.G ]· x ≡ 1π' 8) (sym rep) (fst (snd α)))))
