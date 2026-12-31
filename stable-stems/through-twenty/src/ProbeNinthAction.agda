{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeNinthAction where

-- Change only the ninth track. The first five, the base point of
-- the fibre and the integral coordinate are preserved strictly.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Fin using (Fin)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Empty using (⊥)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop-zero)
open import TwentyRelativeDomain using (K)
open import ProbeUpperAlignment using (L; Low)
import ProbeUpperAlignment
open import MarkedAdjointBoundary using (adj)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (Iso-EM-ΩEM+1; ΩEM+1-gen→EM-0ₖ)
open import HopfInvariantOne.Geometry.SuspensionNormalization using (cup-loop-standard)
import EMTrackClass

import ProbeUpperTurns
open import Cubical.Foundations.GroupoidLaws using (assoc; rUnit; symDistr; rCancel)
open import MarkedAdjointBoundary using (boundary)

Z = K 63
module W = ProbeUpperTurns.Full Z (const∙ _ _) (const∙ _ _) (const∙ _ _) (const∙ _ _) (idfun∙ _)
module D = EMTrackClass.At ℤ/2 62 using (δ)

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
Early : Fin 10 → Type
Early (9 , _) = ⊥
Early i = Low i

module On {B : Pointed₀} (q : B →∙ L) where
  open ProbeUpperAlignment.On q using (Y; slice; part; Aligned; track)
  axis = boundary q ∘∙ adj {A = Z} W.v

  loop : (z : typ Z) (i : Fin 10) → pt L i ≡ pt L i
  loop z i k = W.loop z k i
  each : (y : typ Y) (z : typ Z) (i : Fin 10) → slice i (fst y)
  each y z (0 , tt) = part y (0 , tt)
  each y z (1 , tt) = part y (1 , tt)
  each y z (2 , tt) = part y (2 , tt)
  each y z (3 , tt) = part y (3 , tt)
  each y z (4 , tt) = part y (4 , tt)
  each y z (5 , tt) = part y (5 , tt)
  each y z (6 , tt) = part y (6 , tt)
  each y z (7 , tt) = part y (7 , tt)
  each y z (8 , tt) = part y (8 , tt)
  each y z (9 , tt) = part y (9 , tt) ∙ sym (loop z (9 , tt))
  act : typ Y → typ Z → typ Y
  act y z = fst y , (λ k i → each y z i k)
  private
    abstract
      zero : (i : Fin 10) → loop (pt Z) i ≡ refl
      zero i r k = snd (adj {A = Z} W.v) r k i
      unit : (y : typ Y) (i : Fin 10) → part y i ∙ sym (loop (pt Z) i) ≡ part y i
      unit y i = cong (part y i ∙_) (cong sym (zero i)) ∙ sym (rUnit (part y i))
    base : (y : typ Y) (i : Fin 10) → each y (pt Z) i ≡ part y i
    base y = λ where
      (0 , tt) → refl
      (1 , tt) → refl
      (2 , tt) → refl
      (3 , tt) → refl
      (4 , tt) → refl
      (5 , tt) → refl
      (6 , tt) → refl
      (7 , tt) → refl
      (8 , tt) → refl
      (9 , tt) → unit y (9 , tt)
  left : (y : typ Y) → act y (pt Z) ≡ y
  left y u = fst y , (λ k i → base y i u k)

  abstract
    right : (z : typ Z) → act (pt Y) z ≡ fst axis z
    right z u = pt B , (λ k i → at i u k)
      where
      at : (i : Fin 10) → each (pt Y) z i ≡ part (fst axis z) i
      at = λ where
        (0 , tt) → none (part (pt Y) (0 , tt)) (loop z (0 , tt)) (W.reads z (0 , tt) ∙ cup-loop-zero 45)
        (1 , tt) → none (part (pt Y) (1 , tt)) (loop z (1 , tt)) (W.reads z (1 , tt) ∙ cup-loop-zero 48)
        (2 , tt) → none (part (pt Y) (2 , tt)) (loop z (2 , tt)) (W.reads z (2 , tt) ∙ cup-loop-zero 52)
        (3 , tt) → none (part (pt Y) (3 , tt)) (loop z (3 , tt)) (W.reads z (3 , tt) ∙ cup-loop-zero 53)
        (4 , tt) → none (part (pt Y) (4 , tt)) (loop z (4 , tt)) (W.reads z (4 , tt) ∙ cup-loop-zero 54)
        (5 , tt) → none (part (pt Y) (5 , tt)) (loop z (5 , tt)) (W.reads z (5 , tt) ∙ cup-loop-zero 62)
        (6 , tt) → none (part (pt Y) (6 , tt)) (loop z (6 , tt)) (W.reads z (6 , tt) ∙ cup-loop-zero 60)
        (7 , tt) → none (part (pt Y) (7 , tt)) (loop z (7 , tt)) (W.reads z (7 , tt) ∙ cup-loop-zero 62)
        (8 , tt) → none (part (pt Y) (8 , tt)) (loop z (8 , tt)) (W.reads z (8 , tt) ∙ cup-loop-zero 63)
        (9 , tt) → one (part (pt Y) (9 , tt)) (loop z (9 , tt))

  Core : typ Y → typ Y → Type
  Core y y′ = Σ[ p ∈ fst y ≡ fst y′ ] ((i : Fin 10) → Early i →
    PathP (λ t → slice i (p t)) (part y i) (part y′ i))

  module Along (y y′ : typ Y) (e : Core y y′) where
    p = part y (9 , tt)
    u : fst q (fst y) (9 , tt) ≡ fst q (fst y′) (9 , tt)
    u j = fst q (fst e j) (9 , tt)
    p′ = u ∙ part y′ (9 , tt)
    z : typ Z
    z = D.δ p′ p
    private
      abstract
        moves : loop z (9 , tt) ≡ sym p′ ∙ p
        moves = W.reads z (9 , tt)
          ∙ (λ i → fst (cup-loop-standard 63 i) z)
          ∙ cong (Iso.fun (Iso-EM-ΩEM+1 63)) (ΩEM+1-gen→EM-0ₖ 63 (sym p′ ∙ p))
          ∙ Iso.sec (Iso-EM-ΩEM+1 63) (sym p′ ∙ p)

        last : PathP (λ t → slice (9 , tt) (fst e t)) (each y z (9 , tt)) (part y′ (9 , tt))
        last = cancel p p′ (loop z (9 , tt)) moves ◁ symP (compPath-filler' u (part y′ (9 , tt)))

    align : Aligned (act y z) y′
    align = fst e , λ where
      (0 , tt) tt → snd e (0 , tt) tt
      (1 , tt) tt → snd e (1 , tt) tt
      (2 , tt) tt → snd e (2 , tt) tt
      (3 , tt) tt → snd e (3 , tt) tt
      (4 , tt) tt → snd e (4 , tt) tt
      (5 , tt) ()
      (6 , tt) ()
      (7 , tt) ()
      (8 , tt) ()
      (9 , tt) tt → last
