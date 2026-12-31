{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeHighAction where

-- Strictly preserve the five lower tracks and the Sq⁴ track.
-- This lets us transport a *specified* comparison of low lifts.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Fin using (Fin)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop; cup-loop-zero)
open import ProbeUpperAlignment using (L; d)
import ProbeUpperAlignment
open import MarkedAdjointBoundary using (adj)
import ProbeUpperAxis as J

import ProbeUpperTurns
open import Cubical.Foundations.GroupoidLaws using (assoc; rUnit; symDistr; rCancel)
open import MarkedAdjointBoundary using (boundary)

module W = ProbeUpperTurns.From J.Z (J.I.s ∘∙ J.p₅) J.p₆ J.p₇ J.p₈

private
  abstract
    none : {A : Type} {x y : A} (p : x ≡ y) (l : y ≡ y) → l ≡ refl → p ≡ sym (l ∙ sym p)
    none p l e = cong sym (lUnit (sym p) ∙ cong (_∙ sym p) (sym e))
    one : {A : Type} {x y : A} (p : x ≡ y) (l : y ≡ y) → p ∙ sym l ≡ sym (l ∙ sym p)
    one p l = sym (symDistr l (sym p))
    cancel : {A : Type} {x y : A} (p q : x ≡ y) (l : y ≡ y) → l ≡ sym q ∙ p →
      p ∙ sym l ≡ q
    cancel p q l e = cong (p ∙_) (cong sym e ∙ symDistr (sym q) p)
      ∙ assoc p (sym p) q ∙ cong (_∙ q) (rCancel p) ∙ sym (lUnit q)
module On {B : Pointed₀} (q : B →∙ L) where
  open ProbeUpperAlignment.On q using (Y; slice; part; Aligned; track)
  open ProbeUpperTurns.Compare q using (module At-map)
  axis = boundary q ∘∙ adj {A = J.Z} W.v

  loop : (z : typ J.Z) (i : Fin 10) → pt L i ≡ pt L i
  loop z i k = W.loop z k i
  each : (y : typ Y) (z : typ J.Z) (i : Fin 10) → slice i (fst y)
  each y z (0 , tt) = part y (0 , tt)
  each y z (1 , tt) = part y (1 , tt)
  each y z (2 , tt) = part y (2 , tt)
  each y z (3 , tt) = part y (3 , tt)
  each y z (4 , tt) = part y (4 , tt)
  each y z (5 , tt) = part y (5 , tt) ∙ sym (loop z (5 , tt))
  each y z (6 , tt) = part y (6 , tt) ∙ sym (loop z (6 , tt))
  each y z (7 , tt) = part y (7 , tt) ∙ sym (loop z (7 , tt))
  each y z (8 , tt) = part y (8 , tt) ∙ sym (loop z (8 , tt))
  each y z (9 , tt) = part y (9 , tt)
  act : typ Y → typ J.Z → typ Y
  act y z = fst y , (λ k i → each y z i k)
  private
    abstract
      zero : (i : Fin 10) → loop (pt J.Z) i ≡ refl
      zero i r k = snd (adj {A = J.Z} W.v) r k i
      unit : (y : typ Y) (i : Fin 10) → part y i ∙ sym (loop (pt J.Z) i) ≡ part y i
      unit y i = cong (part y i ∙_) (cong sym (zero i)) ∙ sym (rUnit (part y i))
    base : (y : typ Y) (i : Fin 10) → each y (pt J.Z) i ≡ part y i
    base y = λ where
      (0 , tt) → refl
      (1 , tt) → refl
      (2 , tt) → refl
      (3 , tt) → refl
      (4 , tt) → refl
      (5 , tt) → unit y (5 , tt)
      (6 , tt) → unit y (6 , tt)
      (7 , tt) → unit y (7 , tt)
      (8 , tt) → unit y (8 , tt)
      (9 , tt) → refl
  left : (y : typ Y) → act y (pt J.Z) ≡ y
  left y u = fst y , (λ k i → base y i u k)

  abstract
    right : (z : typ J.Z) → act (pt Y) z ≡ fst axis z
    right z u = pt B , (λ k i → at i u k)
      where
      at : (i : Fin 10) → each (pt Y) z i ≡ part (fst axis z) i
      at = λ where
        (0 , tt) → none (part (pt Y) (0 , tt)) (loop z (0 , tt)) (W.reads z (0 , tt) ∙ cup-loop-zero 45)
        (1 , tt) → none (part (pt Y) (1 , tt)) (loop z (1 , tt)) (W.reads z (1 , tt) ∙ cup-loop-zero 48)
        (2 , tt) → none (part (pt Y) (2 , tt)) (loop z (2 , tt)) (W.reads z (2 , tt) ∙ cup-loop-zero 52)
        (3 , tt) → none (part (pt Y) (3 , tt)) (loop z (3 , tt)) (W.reads z (3 , tt) ∙ cup-loop-zero 53)
        (4 , tt) → none (part (pt Y) (4 , tt)) (loop z (4 , tt)) (W.reads z (4 , tt) ∙ cup-loop-zero 54)
        (5 , tt) → one (part (pt Y) (5 , tt)) (loop z (5 , tt))
        (6 , tt) → one (part (pt Y) (6 , tt)) (loop z (6 , tt))
        (7 , tt) → one (part (pt Y) (7 , tt)) (loop z (7 , tt))
        (8 , tt) → one (part (pt Y) (8 , tt)) (loop z (8 , tt))
        (9 , tt) → none (part (pt Y) (9 , tt)) (loop z (9 , tt)) (W.reads z (9 , tt) ∙ cup-loop-zero 63)

  module From {X : Pointed₀} (g g′ : X →∙ Y) (p : (x : typ X) → Aligned (fst g x) (fst g′ x))
      (s : ProbeUpperAlignment.On.For.Pick q g g′ p) where
    module A = At-map g g′ p
    module D = A.D
    module C = A.Chosen s using (a; module Match)
    module Match (u : X →∙ J.I.Z) (eq : J.I.s ∘∙ u ≡ C.a) where
      open C.Match u eq public using (z)
      module At (x : typ X) where
        private
          base-path = fst (p x)
          target : track (fst (fst g x))
          target = subst track (sym base-path) (snd (fst g′ x))
          square : PathP (λ t → track (base-path t)) target (snd (fst g′ x))
          square = symP (subst-filler track (sym base-path) (snd (fst g′ x)))
          back : (i : Fin 10) → slice i (fst (fst g x))
          back i k = target k i
          abstract
            high : (i : Fin 10) → loop (fst z x) i ≡ cup-loop (d i) (D.turn x i) →
              PathP (λ t → slice i (base-path t))
                (part (fst g x) i ∙ sym (loop (fst z x) i)) (part (fst g′ x) i)
            high i h = cancel (part (fst g x) i) (back i) (loop (fst z x) i)
              (h ∙ D.reads x i) ◁ (λ t k → square t k i)
          join : (i : Fin 10) → PathP (λ t → slice i (base-path t))
            (each (fst g x) (fst z x) i) (part (fst g′ x) i)
          join = λ where
            (0 , tt) → snd (p x) (0 , tt) tt
            (1 , tt) → snd (p x) (1 , tt) tt
            (2 , tt) → snd (p x) (2 , tt) tt
            (3 , tt) → snd (p x) (3 , tt) tt
            (4 , tt) → snd (p x) (4 , tt) tt
            (5 , tt) → high (5 , tt) (W.reads (fst z x) (5 , tt) ∙ cong (cup-loop 62) (funExt⁻ (cong fst eq) x))
            (6 , tt) → high (6 , tt) (W.reads (fst z x) (6 , tt))
            (7 , tt) → high (7 , tt) (W.reads (fst z x) (7 , tt))
            (8 , tt) → high (8 , tt) (W.reads (fst z x) (8 , tt))
            (9 , tt) → snd (p x) (9 , tt) tt
        arrives : act (fst g x) (fst z x) ≡ fst g′ x
        arrives t = base-path t , (λ k i → join i t k)
