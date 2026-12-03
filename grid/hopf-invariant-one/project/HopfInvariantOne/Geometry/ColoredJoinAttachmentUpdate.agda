{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinAttachmentUpdate where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Foundations.Isomorphism using (isoToIsEquiv)
open import Cubical.Data.Sigma using (_×_; Σ; Σ-syntax)
open import Cubical.Data.Sum.Base using (_⊎_) renaming (inl to old; inr to new)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push)
import HopfInvariantOne.Geometry.ColoredJoinAttachmentPresentation as Pres
import HopfInvariantOne.Geometry.ColoredJoinAttachmentRealization as Strict
open import HopfInvariantOne.Geometry.ColoredJoinAttachmentFaces using (Cone; module Pair)

module At {ℓ : Level} {A T V E : Type ℓ} (B D : T → Type ℓ)
  (attach : (c : T) → B c → A) (bd : (c : T) → B c → D c) (disk : V → E) (P : Type ℓ) where
  old-base : Σ T B → A
  old-base (c , b) = attach c b
  old-face : Σ T B → Σ T D
  old-face (c , b) = c , bd c b
  module L = Pres.At old-base old-face
  module R = Strict.At B D attach bd

  module Layer (X : Type ℓ) (low : L.Data X) (upper : V → X) where
    module H = Pres.At upper disk
    module Next (Y : Type ℓ) (high : H.Data Y) where
      Previous = Pushout {A = A × P} {B = X} {C = P} (λ z → L.Data.old low (z .fst)) snd
      Current = Pushout {A = X × P} {B = Y} {C = P} (λ z → H.Data.old high (z .fst)) snd

      inclusion : Previous → Current
      inclusion (inl x) = inl (H.Data.old high x)
      inclusion (inr p) = inr p
      inclusion (push (a , p) j) = push (L.Data.old low a , p) j

      module NewCell (c : T) (p : P) where
        module F = Pair (bd c)
        characteristic : Cone (D c) → Current
        characteristic (inl d) = inl (H.Data.old high (L.Data.cell low (c , d)))
        characteristic (inr tt) = inr p
        characteristic (push d j) = push (L.Data.cell low (c , d) , p) j

        attaching : F.Boundary → Previous
        attaching (inl d) = inl (L.Data.cell low (c , d))
        attaching (inr (inl b)) = inl (L.Data.old low (attach c b))
        attaching (inr (inr tt)) = inr p
        attaching (inr (push b j)) = push (attach c b , p) j
        attaching (push b j) = inl (L.Data.square low (c , b) j)

        commutes : (x : F.Boundary) → characteristic (F.enter x) ≡ inclusion (attaching x)
        commutes (inl d) = refl
        commutes (inr (inl b)) j = inl (H.Data.old high (L.Data.square low (c , b) j))
        commutes (inr (inr tt)) = refl
        commutes (inr (push b t)) j = push (L.Data.square low (c , b) j , p) t
        commutes (push b t) j = inl (H.Data.old high (L.Data.square low (c , b) (t ∧ j)))

      Bounds = V ⊎ (Σ[ c ∈ T ] Σ[ p ∈ P ] Pair.Boundary (bd c))
      Disks = E ⊎ (Σ[ c ∈ T ] Σ[ p ∈ P ] Cone (D c))
      wall : Bounds → Previous
      wall (old v) = inl (upper v)
      wall (new (c , p , x)) = NewCell.attaching c p x
      enter : Bounds → Disks
      enter (old v) = old (disk v)
      enter (new (c , p , x)) = new (c , p , Pair.enter (bd c) x)
      present : Pushout wall enter → Current
      present (inl a) = inclusion a
      present (inr (old e)) = inl (H.Data.cell high e)
      present (inr (new (c , p , x))) = NewCell.characteristic c p x
      present (push (old v) j) = inl (H.Data.square high v (~ j))
      present (push (new (c , p , x)) j) = NewCell.commutes c p x (~ j)

  private
    Goal : (X : Type ℓ) (low : L.Data X) → Type (ℓ-suc ℓ)
    Goal X low = (upper : V → X) (Y : Type ℓ) (high : Layer.H.Data X low upper Y)
      → isEquiv (Layer.H.realize X low upper high) → isEquiv (Layer.Next.present X low upper Y high)

    strict : Goal (Pushout old-base old-face) L.canonical
    strict upper Y high = H.rectify (λ Y high → isEquiv (M.Next.present Y high)) base high
      where
      module M = Layer (Pushout old-base old-face) L.canonical upper
      module H = M.H
      module G = R.Next upper disk P
      module S = M.Next (Pushout upper disk) H.canonical
      walls : G.N.attach-all ≡ S.wall
      walls = funExt λ where
        (old v) → refl
        (new (c , p , inl d)) → refl
        (new (c , p , inr (inl b))) → refl
        (new (c , p , inr (inr tt))) → refl
        (new (c , p , inr (push b j))) → refl
        (new (c , p , push b j)) → refl
      entries : G.N.enter-all ≡ S.enter
      entries = funExt λ where
        (old v) → refl
        (new (c , p , b)) → refl
      inc : (x : S.Previous) → G.N.U.include x ≡ S.inclusion x
      inc (inl x) = refl
      inc (inr p) = refl
      inc (push (a , p) t) = refl
      disk-map : (d : S.Disks) → G.realize (inr d) ≡ S.present (inr d)
      disk-map (old e) = refl
      disk-map (new (c , p , inl d)) = refl
      disk-map (new (c , p , inr tt)) = refl
      disk-map (new (c , p , push d j)) = refl
      crosses : (b : S.Bounds) → PathP
        (λ i → inc (walls i b) i ≡ disk-map (entries i b) i)
        (cong G.realize (push b)) (cong S.present (push b))
      crosses (old v) = refl
      crosses (new (c , p , inl d)) = refl
      crosses (new (c , p , inr (inl b))) = refl
      crosses (new (c , p , inr (inr tt))) = refl
      crosses (new (c , p , inr (push b j))) = refl
      crosses (new (c , p , push b j)) = refl
      compare : PathP (λ i → Pushout (walls i) (entries i) → S.Current) G.realize S.present
      compare i (inl x) = inc x i
      compare i (inr d) = disk-map d i
      compare i (push b j) = crosses b i j
      base : isEquiv (M.Next.present (Pushout upper disk) H.canonical)
      base = transport (λ i → isEquiv (compare i)) (isoToIsEquiv G.equivalence)

  update : (X : Type ℓ) (low : L.Data X) → isEquiv (L.realize low) → Goal X low
  update X low = L.rectify Goal strict low
