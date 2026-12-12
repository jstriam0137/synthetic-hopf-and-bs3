{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=120 #-}
module CrossAction where

-- Remove both precompositions by doubling every quaternionic variable.
-- Applying the pointwise sixteenth power is enough. Left translation
-- of the meridians then contracts by moving the south pole.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (rUnit; rCancel; assoc; cong-∙)
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.HITs.Susp using (Susp; north; south; merid; suspFun)
open import CrossQuad using (dbl; quad; carries; cancel)
open import CrossBase using (Seven; twice)
open import CrossPower using (Loops; bottom; sixteen; induced)
import MixedJoin

private
  variable X : Type₀
  variable x y : X

  expand : {v : x ≡ x} (h : v ≡ refl) (f : Seven → Seven → v ≡ v) →
    ((z w : Seven) → f (twice z) (twice w) ≡ refl) →
    (z w : Seven) → cong quad (cong quad (f z w)) ≡ refl
  expand h f g z w = carries (cong quad h ∙ cong dbl (sym (rUnit refl)) ∙ sym (rUnit refl))
    (cong quad (f z w)) (cancel (λ y → cong quad (f y w))
      (λ a → carries h (f (twice a) w) (cancel (f (twice a)) (g a) w)) z)

  build : {A X : Type₀} {x y : X} → (A → x ≡ y) → Susp A → X
  build {x = x} h north = x
  build {y = y} h south = y
  build h (merid a i) = h a i

  slide : {A X : Type₀} {x y : X} (h : A → x ≡ y) (r : y ≡ y) →
    build h ≡ build (λ a → h a ∙ r)
  slide {x = x} h r i north = x
  slide h r i south = r i
  slide h r i (merid a j) = compPath-filler (h a) r i j

module On (A : Type₀) (k : ℕ) (u : A) (mark : Seven → A) (m : Seven → Seven → Seven) where
  private
    Y = Loops A
    f : Susp A → Y
    f = bottom k
    n = f north
    s = f south
    read : A → n ≡ s
    read a = cong f (merid a)
    r = read u

    north-id : n ≡ refl
    north-id = at k
      where
      at : (j : ℕ) → bottom j (north {A = A}) ≡ refl
      at 0 = refl
      at (ℕ.suc j) = cong₂ _∙_ (rCancel (merid north)) (at j) ∙ sym (rUnit refl)

    first second : Seven → Seven → n ≡ s
    first z w = read (mark w) ∙ (sym r ∙ read (mark z))
    second z w = read (mark (m z w))
    defect : Seven → Seven → n ≡ n
    defect z w = first z w ∙ sym (second z w)

    χ : Y → Y
    χ y = quad (quad y)
    b : Seven → χ n ≡ χ s
    b w = cong χ (read (mark w))
    t : Seven → χ s ≡ χ s
    t z = cong χ (sym r ∙ read (mark z))

  Law : Type₀
  Law = (z w : Seven) → (read (mark (twice w)) ∙ sym r) ∙ read (mark (twice z))
    ≡ second (twice z) (twice w)

  private
    close : Law → (z w : Seven) → defect (twice z) (twice w) ≡ refl
    close law z w = cong (_∙ sym (second (twice z) (twice w)))
      (assoc (read (mark (twice w))) (sym r) (read (mark (twice z))) ∙ law z w)
      ∙ rCancel (second (twice z) (twice w))

    separate : Law → (z w : Seven) → b w ∙ t z ≡ cong χ (second z w)
    separate law z w = sym (cong-∙ χ (read (mark w)) (sym r ∙ read (mark z)))
      ∙ MixedJoin.cancel _ _ (sym (cong-∙ χ (first z w) (sym (second z w)))
        ∙ expand north-id defect (close law) z w)

    compute : (z : Seven) → build (λ w → cong χ (second z w)) ≡
      induced (16 · k) (λ w → mark (m z w))
    compute z = decode ∙ funExt (λ v → sixteen k (suspFun (λ w → mark (m z w)) v))
      where
      decode : build (λ w → cong χ (second z w)) ≡
        (λ v → χ (f (suspFun (λ w → mark (m z w)) v)))
      decode i north = χ n
      decode i south = χ s
      decode i (merid a j) = cong χ (second z a) j

    contract : Law → (z : Seven) → build b ≡ induced (16 · k) (λ w → mark (m z w))
    contract law z = slide b (t z) ∙ cong build (funExt (separate law z)) ∙ compute z

  abstract
    constant : Law → (z z' : Seven) →
      induced (16 · k) (λ w → mark (m z w)) ≡ induced (16 · k) (λ w → mark (m z' w))
    constant h z z' = sym (contract h z) ∙ contract h z'
