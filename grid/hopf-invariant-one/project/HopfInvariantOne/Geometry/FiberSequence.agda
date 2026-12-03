{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.FiberSequence where

-- Audit 0.1: for an actual fiber projection F → X of q : X →∙ Y,
-- its homotopy fiber is pointed equivalent to Ω Y. This statement has
-- no connectivity, stable-range, cohomology, or spectral-sequence premise.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (symIso)
open import Cubical.Foundations.Transport using (substInPaths)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma

private
  variable
    ℓ ℓ′ : Level

change-start-iso : {A : Type ℓ} {a b c : A} (p : a ≡ b)
  → Iso (a ≡ c) (b ≡ c)
Iso.fun (change-start-iso p) q = sym p ∙ q
Iso.inv (change-start-iso p) q = p ∙ q
Iso.sec (change-start-iso p) q =
  assoc (sym p) p q ∙ cong (_∙ q) (lCancel p) ∙ sym (lUnit q)
Iso.ret (change-start-iso p) q =
  assoc p (sym p) q ∙ cong (_∙ q) (rCancel p) ∙ sym (lUnit q)

module FiberSequence {X : Pointed ℓ} {Y : Pointed ℓ′} (q : X →∙ Y) where

  F : Pointed (ℓ-max ℓ ℓ′)
  F = fiber∙ q

  inclusion : F →∙ X
  inclusion .fst = fst
  inclusion .snd = refl

  fiber-loop-iso : Iso (typ (fiber∙ inclusion)) (typ (Ω Y))
  fiber-loop-iso = compIso
    (invIso (fiberProjIso (typ X) (λ x → q .fst x ≡ pt Y) (pt X)))
    (change-start-iso (q .snd))

  fiber-loop-equiv : fiber∙ inclusion ≃∙ Ω Y
  fiber-loop-equiv .fst = isoToEquiv fiber-loop-iso
  fiber-loop-equiv .snd =
    cong (sym (q .snd) ∙_)
      (substRefl {B = λ x → q .fst x ≡ pt Y} (q .snd))
    ∙ lCancel (q .snd)

  -- The precise representative computed by the equivalence. In particular
  -- the chosen pointedness path of q is retained, not discarded.
  representative : (a : typ X) (null : q .fst a ≡ pt Y) (p : a ≡ pt X)
    → Iso.fun fiber-loop-iso ((a , null) , p)
    ≡ sym (q .snd) ∙ subst (λ x → q .fst x ≡ pt Y) p null
  representative a null p = refl

  -- The arrow square (F → X) → (* → Y) uses the displayed fiber
  -- nullhomotopy. Its induced map on fibers has this orientation.
  canonical-map : typ (fiber∙ inclusion) → typ (Ω Y)
  canonical-map ((a , null) , p) =
    sym null ∙ cong (q .fst) p ∙ q .snd

  canonical-loop-iso : Iso (typ (fiber∙ inclusion)) (typ (Ω Y))
  canonical-loop-iso = compIso fiber-loop-iso symIso

  canonical-representative : (a : typ X) (null : q .fst a ≡ pt Y)
    (p : a ≡ pt X)
    → Iso.fun canonical-loop-iso ((a , null) , p)
      ≡ canonical-map ((a , null) , p)
  canonical-representative a null p =
    cong (λ t → sym (sym (q .snd) ∙ t)) transport-path
    ∙ symDistr (sym (q .snd)) (sym (cong (q .fst) p) ∙ null)
    ∙ cong (_∙ q .snd) (symDistr (sym (cong (q .fst) p)) null)
    ∙ sym (assoc (sym null) (cong (q .fst) p) (q .snd))
    where
    transport-path : subst (λ x → q .fst x ≡ pt Y) p null
      ≡ sym (cong (q .fst) p) ∙ null
    transport-path = substInPaths (q .fst) (λ _ → pt Y) p null
      ∙ cong (sym (cong (q .fst) p) ∙_) (sym (rUnit null))

  canonical-fiber-equivalence : fiber∙ inclusion ≃∙ Ω Y
  canonical-fiber-equivalence .fst .fst = canonical-map
  canonical-fiber-equivalence .fst .snd =
    subst isEquiv (funExt (λ { ((a , null) , p) → canonical-representative a null p }))
      (isoToIsEquiv canonical-loop-iso)
  canonical-fiber-equivalence .snd =
    sym (canonical-representative (pt X) (q .snd) refl)
    ∙ cong sym (fiber-loop-equiv .snd)
