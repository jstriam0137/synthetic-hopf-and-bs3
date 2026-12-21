{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ShuffleFamily where

-- The free data of a pair of adjacent nulls retract onto ΩC.
-- We keep the entire pointed path p in order to read a meridian.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Susp using
  (Susp; Susp∙; north; south; merid; suspFun; suspFun∙; invSusp)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import HigherStems.TodaShuffle as Shuffle
import HigherStems.Toda as Toda
import ShuffleCone

private
  -- The path algebra in a shuffle square.  Path induction leaves only
  -- the arbitrary loop u, so this does not assert commutativity of paths.
  module Word {X : Type₀} {x : X} where
    Law : {y z w : X} → (v : x ≡ y) → (s : y ≡ z) →
      (t : z ≡ w) → (u : x ≡ z) → Type₀
    Law v s t u = Square (sym (v ∙ s ∙ t) ∙ u ∙ t)
      (sym (sym u ∙ v ∙ s)) (sym t) (sym t)

    zero : (u : x ≡ x) → Law refl refl refl u
    zero u = left ∙ sym right
      where
      units : refl {x = x} ∙ refl ∙ refl ≡ refl
      units = cong (refl ∙_) (sym (rUnit refl)) ∙ sym (rUnit refl)

      left : sym (refl ∙ refl ∙ refl) ∙ u ∙ refl ≡ u
      left = cong (λ p → sym p ∙ u ∙ refl) units
        ∙ cong (refl ∙_) (sym (rUnit u)) ∙ sym (lUnit u)

      right : sym (sym u ∙ refl ∙ refl) ≡ u
      right = cong sym
        (cong (sym u ∙_) (sym (rUnit refl)) ∙ sym (rUnit (sym u)))

    one : {w : X} → (t : x ≡ w) → (u : x ≡ x) → Law refl refl t u
    one = J (λ w t → (u : x ≡ x) → Law refl refl t u) zero

    two : {z : X} → (s : x ≡ z) →
      {w : X} → (t : z ≡ w) → (u : x ≡ z) → Law refl s t u
    two = J (λ z s → {w : X} → (t : z ≡ w) →
      (u : x ≡ z) → Law refl s t u) one

    square : {y : X} → (v : x ≡ y) → {z w : X} →
      (s : y ≡ z) → (t : z ≡ w) → (u : x ≡ z) → Law v s t u
    square = J (λ y v → {z w : X} → (s : y ≡ z) →
      (t : z ≡ w) → (u : x ≡ z) → Law v s t u)
      (λ {z} {w} s t u → two {z} s {w} t u)


module At {B C : Pointed₀} (g : B →∙ C) where
  Z = Σ[ b ∈ typ B ] fst g b ≡ pt C
  V = Σ[ z ∈ Z ] fst z ≡ pt B
  inner : V → pt C ≡ pt C
  inner ((b , q) , r) = sym q ∙ cong (fst g) r ∙ snd g

  module AtD {D : Pointed₀} (f : C →∙ D) (p : f ∘∙ g ≡ const∙ _ _) where
    outer : Z → pt D ≡ pt D
    outer (b , q) = sym (λ i → fst (p i) b) ∙ cong (fst f) q ∙ snd f

    module Raw (W : Pointed₀) (a : typ W → V) where
      b : typ W → typ B
      b = λ w → fst (fst (a w))
      Q : (w : typ W) → fst g (b w) ≡ pt C
      Q = λ w → snd (fst (a w))
      R : (w : typ W) → b w ≡ pt B
      R = λ w → snd (a w)
      lo : Susp∙ (typ W) →∙ C
      fst lo north = pt C
      fst lo south = pt C
      fst lo (merid w i) = inner (a w) i
      snd lo = refl
      hi : Susp∙ (typ W) →∙ D
      fst hi north = pt D
      fst hi south = pt D
      fst hi (merid w i) = outer (fst (a w)) i
      snd hi = refl ∙ refl

      P : (x : typ B) → f .fst (g .fst x) ≡ pt D
      P x i = p i .fst x

      U : (w : typ W) → f .fst (g .fst (b w)) ≡ f .fst (pt C)
      U w = cong (f .fst) (Q w)

      V₁ : (w : typ W) → f .fst (g .fst (b w)) ≡ f .fst (g .fst (pt B))
      V₁ w = cong (λ b → f .fst (g .fst b)) (R w)

      S : f .fst (g .fst (pt B)) ≡ f .fst (pt C)
      S = cong (f .fst) (g .snd)

      -- The pointed equality p includes precisely the coherence needed
      -- at the endpoint of r.  A free nullhomotopy of f g would not suffice.
      at-base : P (pt B) ≡ S ∙ f .snd
      at-base = rUnit (P (pt B))
        ∙ Square→compPath (λ i j → p i .snd j)
        ∙ sym (rUnit (S ∙ f .snd))

      along : (w : typ W) → P (b w) ≡ V₁ w ∙ S ∙ f .snd
      along w = rUnit (P (b w))
        ∙ sym (Square→compPath (λ i j → p j .fst (R w i)))
        ∙ cong (V₁ w ∙_) at-base

      upper : (w : typ W) → outer (fst (a w))
        ≡ sym (V₁ w ∙ S ∙ f .snd) ∙ U w ∙ f .snd
      upper w = cong (λ a → sym a ∙ U w ∙ f .snd) (along w)

      inner-word : (w : typ W) → cong (f .fst) (sym (inner (a w)))
        ≡ sym (sym (U w) ∙ V₁ w ∙ S)
      inner-word w = cong sym
        (cong-∙ (f .fst) (sym (Q w)) (cong (g .fst) (R w) ∙ g .snd)
          ∙ cong (sym (U w) ∙_)
            (cong-∙ (f .fst) (cong (g .fst) (R w)) (g .snd)))

      square : (w : typ W) → Square (outer (fst (a w)))
        (cong (f .fst) (sym (inner (a w)))) (sym (f .snd)) (sym (f .snd))
      square w = subst (λ u → Square u
          (cong (f .fst) (sym (inner (a w)))) (sym (f .snd)) (sym (f .snd)))
        (sym (upper w))
        (subst (λ v → Square
            (sym (V₁ w ∙ S ∙ f .snd) ∙ U w ∙ f .snd) v
            (sym (f .snd)) (sym (f .snd)))
          (sym (inner-word w)) (Word.square (V₁ w) S (f .snd) (U w)))

      -- The two free maps are homotopic, with the point path of f at both
      -- poles and inverse meridians on the inner Toda representative.
      comparison : (x : Susp (typ W)) →
        fst hi x
          ≡ f .fst (fst lo (invSusp x))
      comparison north = sym (f .snd)
      comparison south = sym (f .snd)
      comparison (merid w i) j = square w j i


      null : lo ≡ const∙ _ _ → hi ≡ const∙ _ _
      null t = constantPointed≡ hi
        (funExt comparison ∙ cong (λ z x → f .fst (z (invSusp x))) (cong fst t)
          ∙ funExt (λ _ → f .snd))
