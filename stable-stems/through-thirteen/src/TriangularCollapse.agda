{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TriangularCollapse where

-- The second letter disappears under a projection that kills it.
-- Keep just the two nullhomotopies on the first letter. The short
-- and long routes have different domains, so the latter must still
-- be pulled back along the final arrow.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Susp using (Susp∙; north; south; merid)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Connected using (isConnected)
open import SuspendedClasses using (pointed)
open import HigherStems.TodaNullVariation using (module Adjunct)
import TriangularToda as T

module Scalar {A B C J X : Pointed₀} {Z : Type₀} {z : Z}
    (a : typ C → Z) (d : J →∙ C) (h : B →∙ C)
    (r : X →∙ J) (t : A →∙ B) (v : X →∙ A) where
  Left = (x : typ J) → a (fst d x) ≡ z
  Right = d ∘∙ r ≡ h ∘∙ (t ∘∙ v)
  Diagonal = (x : typ A) → a (fst h (fst t x)) ≡ z

  path : Left → Right → Diagonal → (x : typ X) → z ≡ z
  path l e q x = sym (l (fst r x)) ∙ cong (λ k → a (fst k x)) e ∙ q (fst v x)

  value : Left → Right → Diagonal → Susp∙ (typ X) →∙ (Z , z)
  fst (value l e q) north = z
  fst (value l e q) south = z
  fst (value l e q) (merid x i) = path l e q x i
  snd (value l e q) = refl

private
  abstract
    end : {U Z : Type₀} (f : U → Z) (p : U) (z : Z)
      (e : (u : U) → f u ≡ z) (r : f p ≡ z) → (u : U) (h : u ≡ p) →
      cong f h ∙ r ≡ e u ∙ sym (e p) ∙ r
    end f p z e r u h = J (λ u h → cong f (sym h) ∙ r ≡ e u ∙ sym (e p) ∙ r)
      (sym (assoc (e p) (sym (e p)) r ∙ cong (_∙ r) (rCancel (e p)))) (sym h)

module For {A B C J₀ X Y : Pointed₀} {Z : Type₀}
  (a : C →∙ Y) (b : B →∙ Y) (d : J₀ →∙ C) (h : B →∙ C)
  (u : B →∙ B) (r : X →∙ J₀) (t : A →∙ B) (v : X →∙ A)
  (j : typ Y → Z) (conn : isConnected 3 Z)
  (erase : (x : typ B) → j (fst b x) ≡ j (pt Y)) where
  module W = T.For a b d h u r t v
  open W using (Left; Right; Diagonal; s; Fill)
  first-route : Left → Fill
  first-route p = cong (_∘∙ r) p ∙ ΣPathP (refl , sym (rUnit refl))

  other-route : Right → Diagonal → W.Lower → Fill
  other-route e q w = ∘∙-assoc a d r ∙ cong (a ∘∙_) e ∙ sym (∘∙-assoc a h s)
    ∙ sym (∘∙-assoc (a ∘∙ h) t v) ∙ cong (_∘∙ v) q
    ∙ ∘∙-assoc (b ∘∙ u) t v ∙ ∘∙-assoc b u s ∙ cong (b ∘∙_) (sym (∘∙-assoc u t v)) ∙ w


  module R = Scalar {z = j (pt Y)} (j ∘ fst a) d h r t v
  module L = Adjunct X Y
  project : Y →∙ (Z , j (pt Y))
  project = j , refl
  Lower = (u ∘∙ t) ∘∙ v ≡ const∙ _ _

  tail : Lower → W.Lower
  tail w = cong (b ∘∙_) w ∙ snd (post∘∙ X b)

  short : W.Left → R.Left
  short l y = cong (λ k → j (fst k y)) l
  clean : typ B → Z
  clean = j ∘ fst b
  diagonal : W.Diagonal → R.Diagonal
  diagonal q y = cong (λ k → j (fst k y)) q ∙
    erase (fst u (fst t y)) ∙ sym (erase (pt B)) ∙ cong j (snd b)

  private
    at : typ X → (X →∙ Y) → Z
    at x k = j (fst k x)
    at' : typ X → (X →∙ B) → Z
    at' x k = clean (fst k x)

    abstract
      final : (w : Lower) (x : typ X) → cong (at x) (tail w) ≡
        erase (fst u (fst t (fst v x))) ∙ sym (erase (pt B)) ∙ cong j (snd b)
      final w x = cong-∙ (at x) (cong (b ∘∙_) w) (snd (post∘∙ X b))
        ∙ end clean (pt B) _ erase (cong j (snd b)) _ (cong (λ k → fst k x) w)

      done : (l : W.Left) (x : typ X) → cong (at x) (first-route l) ≡ short l (fst r x)
      done l x = cong-∙ (at x) (cong (_∘∙ r) l) (ΣPathP (refl , sym (rUnit refl)))
        ∙ sym (rUnit _)

    long : (e : W.Right) (q : W.Diagonal) (w : Lower) (x : typ X) →
      cong (at x) (other-route e q (tail w)) ≡
      cong (λ k → j (fst a (fst k x))) e ∙ diagonal q (fst v x)
    long e q w x = cong-∙ f p₁ (p₂ ∙ p₃ ∙ p₄ ∙ p₅ ∙ p₆ ∙ p₇ ∙ p₈ ∙ tail w)
      ∙ sym (lUnit _) ∙ cong-∙ f p₂ (p₃ ∙ p₄ ∙ p₅ ∙ p₆ ∙ p₇ ∙ p₈ ∙ tail w)
      ∙ cong (cong f p₂ ∙_)
        (cong-∙ f p₃ (p₄ ∙ p₅ ∙ p₆ ∙ p₇ ∙ p₈ ∙ tail w) ∙ sym (lUnit _)
        ∙ cong-∙ f p₄ (p₅ ∙ p₆ ∙ p₇ ∙ p₈ ∙ tail w) ∙ sym (lUnit _)
        ∙ cong-∙ f p₅ (p₆ ∙ p₇ ∙ p₈ ∙ tail w)
        ∙ cong (cong f p₅ ∙_)
          (cong-∙ f p₆ (p₇ ∙ p₈ ∙ tail w) ∙ sym (lUnit _)
          ∙ cong-∙ f p₇ (p₈ ∙ tail w) ∙ sym (lUnit _)
          ∙ cong-∙ f p₈ (tail w) ∙ sym (lUnit _) ∙ final w x))
      where
      f = at x
      p₁ = ∘∙-assoc a d r
      p₂ = cong (a ∘∙_) e
      p₃ = sym (∘∙-assoc a h W.s)
      p₄ = sym (∘∙-assoc (a ∘∙ h) t v)
      p₅ = cong (_∘∙ v) q
      p₆ = ∘∙-assoc (b ∘∙ u) t v
      p₇ = ∘∙-assoc b u W.s
      p₈ = cong (b ∘∙_) (sym (∘∙-assoc u t v))

  abstract
    read : (l : W.Left) (e : W.Right) (q : W.Diagonal) (w : Lower) →
      ∣ project ∘∙ L.map (sym (first-route l) ∙ other-route e q (tail w)) ∣₂ ≡
      ∣ R.value (short l) e (diagonal q) ∣₂
    read l e q w = pointed conn _ _ (funExt λ
      { north → refl
      ; south → refl
      ; (merid x i) k → (cong-∙ (at x) (sym (first-route l)) (other-route e q (tail w))
        ∙ cong₂ _∙_ (cong sym (done l x)) (long e q w x)) k i })

open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedPathP)
open import Cubical.HITs.Susp using (suspFun∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST

-- A homotopy of ordinary maps is enough here. The difference of
-- the two fillings is based using simple connectivity, and its
-- adjunct tests whether precomposition kills the ambiguity.
module Free {A B Z : Pointed₀} (v : A →∙ B)
  (conn : isConnected 3 (typ Z))
  (kill : (u : Susp∙ (typ B) →∙ Z) →
    ∣ u ∘∙ suspFun∙ (fst v) ∣₂ ≡ ∣ const∙ (Susp∙ (typ A)) Z ∣₂) where
  private
    module L = Adjunct B Z
    module R = Adjunct A Z
    Loop = pt Z ≡ pt Z
    based : {D : Pointed₀} (r : typ D → Loop) (b : r (pt D) ≡ refl) → const∙ D Z ≡ const∙ D Z
    based {D} r b = ΣPathP (funExt r , λ i j → b j i)
    abstract
      reduce : (r : typ B → Loop) → PT.∥ (r ∘ fst v) ≡ (λ _ → refl) ∥₁
      reduce r = Tr.rec PT.squash₁ (λ b →
        let l = based {D = B} r b
            a = based {D = A} (r ∘ fst v) (cong r (snd v) ∙ b)
        in PT.map (λ h → cong (λ p x i → fst (p i) x) h)
          (R.null-loop a (pointed conn _ (L.map l ∘∙ suspFun∙ (fst v)) (funExt λ
            { north → refl ; south → refl ; (merid x i) → refl }) ∙ kill (L.map l))))
        (fst (isConnectedPath 1 (isConnectedPath 2 conn _ _) _ _))

  abstract
    same : {f : typ B → typ Z} (p q : (x : typ B) → f x ≡ pt Z) →
      PT.∥ Path ((x : typ A) → f (fst v x) ≡ pt Z) (λ x → p (fst v x)) (λ x → q (fst v x)) ∥₁
    same p q = PT.map (λ e → funExt λ x →
      let u = p (fst v x)
          w = q (fst v x)
      in rUnit u ∙ cong (u ∙_) (sym (funExt⁻ e x)) ∙ assoc u (sym u) w
        ∙ cong (_∙ w) (rCancel u) ∙ sym (lUnit w))
      (reduce (λ y → sym (p y) ∙ q y))

abstract
  represented : {A B : Type₀} (c : isSet B) (f : A → B)
    (k : (x y : A) → f x ≡ f y) (t : PT.∥ A ∥₁) →
    PT.∥ Σ[ x ∈ A ] f x ≡ PT.rec→Set c f k t ∥₁
  represented c f k = PT.elim (λ _ → PT.squash₁) λ x → PT.∣ x , refl ∣₁

  from-set : {A : Type₀} (t : ST.∥ A ∥₂) →
    PT.∥ Σ[ x ∈ A ] ∣ x ∣₂ ≡ t ∥₁
  from-set = ST.elim (λ _ → isProp→isSet PT.squash₁) λ x → PT.∣ x , refl ∣₁
