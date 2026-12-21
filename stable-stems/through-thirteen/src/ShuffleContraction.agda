{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ShuffleContraction where

-- The inner filler contracts the combined data (b,q,r) up to
-- a constant family. No functorial choice of filler is needed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Susp using (Susp; Susp∙; north; south; merid)
open import Cubical.Homotopy.Loopspace using (ΩfunExtIso; Ω)
import ShuffleFamily

module For {B C : Pointed₀} (g : B →∙ C) where
  open ShuffleFamily.At g
  private
    back : (pt C ≡ pt C) → V
    back u = (pt B , (refl ∙ snd g) ∙ sym u) , refl
    cancel : {a c : typ C} (q t : a ≡ c) → t ∙ sym (sym q ∙ t) ≡ q
    cancel q t = cong (t ∙_) (symDistr (sym q) t)
      ∙ assoc t (sym t) q ∙ cong (_∙ q) (rCancel t) ∙ sym (lUnit q)
    undo : (z : V) → back (inner z) ≡ z
    undo ((b , q) , r) = J (λ x e → (w : fst g x ≡ pt C) →
      back (inner ((x , w) , sym e)) ≡ ((x , w) , sym e))
      (λ w → cong {B = λ _ → V} (λ z → (pt B , z) , refl) (cancel w (refl ∙ snd g))) (sym r) q

  abstract
    contract : {W : Pointed₀} {D : Pointed₀} (f : C →∙ D) (p : f ∘∙ g ≡ const∙ _ _)
      (a : typ W → V) → AtD.Raw.lo f p W a ≡ const∙ _ _ → a ≡ (λ _ → a (pt W))
    contract {W} f p a t = funExt λ w → sym (undo (a w))
      ∙ cong back (square w (pt W)) ∙ undo (a (pt W))
      where
      square : (v w : typ W) → inner (a v) ≡ inner (a w)
      square v w j i = hcomp (λ l → λ { (i = i0) → fst (t (~ l)) north
                                           ; (i = i1) → fst (t (~ l)) south
                                           ; (j = i0) → fst (t (~ l)) (merid v i)
                                           ; (j = i1) → fst (t (~ l)) (merid w i) }) (pt C)

-- Two null paths with uniform meridians have trivial difference.
module Uniform {W D : Pointed₀} where
  X = Susp∙ (typ W)
  private
    module E = Iso (ΩfunExtIso X D)
    constant : {A : Type₀} (u : Susp (typ W) → A) →
      ((w : typ W) → cong u (merid w) ≡ cong u (merid (pt W))) → (x : Susp (typ W)) → u x ≡ u north
    constant u e north = refl
    constant u e south = sym (cong u (merid (pt W)))
    constant u e (merid w i) j = hcomp (λ l → λ { (i = i0) → u north ; (i = i1) → u (merid (pt W) (~ j)) ; (j = i0) → e w (~ l) i ; (j = i1) → u north }) (u (merid (pt W) (i ∧ ~ j)))

  abstract
    same : {x : X →∙ D} (s t : x ≡ const∙ _ _) →
      ((w : typ W) → cong (fst (E.fun (sym s ∙ t))) (merid w)
          ≡ cong (fst (E.fun (sym s ∙ t))) (merid (pt W))) → s ≡ t
    same s t e = rUnit s ∙ cong (s ∙_) (sym zero) ∙ assoc s (sym s) t
      ∙ cong (_∙ t) (rCancel s) ∙ sym (lUnit t)
      where
      v : X →∙ Ω D
      v = E.fun (sym s ∙ t)
      zero : sym s ∙ t ≡ refl
      zero = cong E.inv (constantPointed≡ v (funExt λ x → constant (fst v) e x ∙ snd v))
