{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinCochainSphere where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; isEquiv; compEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (cofib∙; inl; inr; push)
open import Cubical.Homotopy.Loopspace using (Ω)
open import HopfInvariantOne.Geometry.ColoredJoinAttachingMaps using (into; pair; boundary)
open import HopfInvariantOne.Geometry.ColoredJoinCells using (Disk)
open import HopfInvariantOne.Geometry.ColoredJoinCochain using (Loops; universal; track; on-sphere)
import HopfInvariantOne.Geometry.ColoredJoinAttachmentFaces as F
import HopfInvariantOne.Geometry.ColoredJoinRadialEquivalence as Rad
import HopfInvariantOne.Geometry.CofiberCounit as C

private
  f : (s : ℕ) → boundary (pair s) → Disk s
  f = λ s → into (pair s)
  packet : (s : ℕ) (Z : Pointed₀) → typ (Loops s Z) → C.ConeData (f s) Z
  packet s Z h = universal s Z h , track s Z h

  base : (Z : Pointed₀) → Iso (typ Z) (C.ConeData (f zero) Z)
  Iso.fun (base Z) = packet 0 Z
  Iso.inv (base Z) c = c .fst tt
  Iso.sec (base Z) c i .fst tt = c .fst tt
  Iso.sec (base Z) c i .snd ()
  Iso.ret (base Z) _ = refl

  boundary-path : (s : ℕ) → F.Pair.enter (f s) ≡ f (suc s)
  boundary-path s = funExt λ where
    (inl d) → refl
    (inr (inl b)) → refl
    (inr (inr tt)) → refl
    (inr (push b j)) → refl
    (push b j) → refl

  bridge : (s : ℕ) (Z : Pointed₀) (h : typ (Loops (suc s) Z)) →
    PathP (λ i → C.ConeData (boundary-path s i) Z)
      (Rad.At.radial (f s) Z (packet s (Ω Z) h)) (packet (suc s) Z h)
  bridge s Z h i .fst (inl d) = pt Z
  bridge s Z h i .fst (inr tt) = pt Z
  bridge s Z h i .fst (push d t) = universal s (Ω Z) h d t
  bridge s Z h i .snd (inl d) = refl
  bridge s Z h i .snd (inr (inl b)) = refl
  bridge s Z h i .snd (inr (inr tt)) = refl
  bridge s Z h i .snd (inr (push b t)) j = track s (Ω Z) h b j t
  bridge s Z h i .snd (push b t) = refl

packet-equivalence : (s : ℕ) (Z : Pointed₀) → isEquiv (packet s Z)
packet-equivalence zero Z = isoToEquiv (base Z) .snd
packet-equivalence (suc s) Z = transport (λ i → isEquiv (λ h → bridge s Z h i))
  (compEquiv (packet s (Ω Z) , packet-equivalence s (Ω Z)) (Rad.At.equivalence (f s) Z) .snd)

equivalence : (s : ℕ) (Z : Pointed₀) → typ (Loops s Z) ≃ (cofib∙ (into (pair s)) →∙ Z)
equivalence s Z = compEquiv (packet s Z , packet-equivalence s Z) (isoToEquiv (C.cofiberMappingIso (f s) Z))
on-sphere-is-equiv : (s : ℕ) (Z : Pointed₀) → isEquiv (on-sphere s Z)
on-sphere-is-equiv s Z = equivalence s Z .snd
