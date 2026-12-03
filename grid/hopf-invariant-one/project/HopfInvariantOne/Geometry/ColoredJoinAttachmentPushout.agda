{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinAttachmentPushout where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; invIso; compIso; codomainIsoDep)
open import Cubical.Data.Sigma using (Σ; Σ-syntax; Σ-cong-iso-snd)
open import Cubical.Data.Sum.Base using (_⊎_) renaming (inl to old; inr to new)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push)
import HopfInvariantOne.Geometry.ColoredJoinAttachmentFaces as Faces
import HopfInvariantOne.Geometry.ColoredJoinAttachmentConeExtension as Cone

module At {ℓ : Level} {A T : Type ℓ} (B D : T → Type ℓ)
  (attach : (c : T) → B c → A) (bd : (c : T) → B c → D c) where
  module F = Faces.At B D attach bd
  module Next {V E : Type ℓ} (upper : V → F.U.Middle) (disk : V → E) (P : Type ℓ) where
    module G = F.Next upper disk P
    module U = G.N
    module Cell = G.Cell

    Boundaries = V ⊎ (Σ[ c ∈ T ] Σ[ p ∈ P ] Faces.Pair.Boundary (bd c))
    Disks = E ⊎ (Σ[ c ∈ T ] Σ[ p ∈ P ] Faces.Cone (D c))
    attach-all : Boundaries → U.Previous
    attach-all (old v) = inl (upper v)
    attach-all (new (c , p , x)) = Cell.attaching c p x
    enter-all : Boundaries → Disks
    enter-all (old v) = old (disk v)
    enter-all (new (c , p , x)) = new (c , p , Faces.Pair.enter (bd c) x)
    Attached = Pushout attach-all enter-all

    module Mapping {ℓ' : Level} (Z : Type ℓ') where
      module M = U.Mapping Z
      module Ex = M.Extension
      module C (w : U.Previous → Z) (c : T) (p : P) =
        Cone.At (bd c) (λ x → w (Cell.attaching c p x))
      Forms : ((w : U.Previous → Z) → (c : T) → P → Type (ℓ-max ℓ ℓ')) → Type (ℓ-max ℓ ℓ')
      Forms H = Σ[ w ∈ (U.Previous → Z) ] Σ[ h ∈ (E → Z) ]
        Σ[ path ∈ ((v : V) → w (inl (upper v)) ≡ h (disk v)) ] ((c : T) (p : P) → H w c p)
      radial-form : Iso M.Extension (Forms C.Reduced)
      Iso.fun radial-form u = Ex.predecessor u , Ex.old-cell u , Ex.old-face u ,
        λ c p → (λ d → Ex.radial u (c , d) p) , (λ b i → Ex.side u (c , b) p (~ i))
      Ex.predecessor (Iso.inv radial-form (w , h , path , cells)) = w
      Ex.old-cell (Iso.inv radial-form (w , h , path , cells)) = h
      Ex.old-face (Iso.inv radial-form (w , h , path , cells)) = path
      Ex.radial (Iso.inv radial-form (w , h , path , cells)) (c , d) p = cells c p .fst d
      Ex.side (Iso.inv radial-form (w , h , path , cells)) (c , b) p i = cells c p .snd b (~ i)
      Iso.sec radial-form _ = refl
      Iso.ret radial-form _ = refl

      restore-disks : Iso (Forms C.Reduced) (Forms C.Actual)
      restore-disks = Σ-cong-iso-snd λ w → Σ-cong-iso-snd λ h → Σ-cong-iso-snd λ path →
        codomainIsoDep λ c → codomainIsoDep λ p → invIso (C.reduce w c p)

      ordinary : Iso (Attached → Z) (Forms C.Actual)
      Iso.fun ordinary h = (λ x → h (inl x)) , (λ e → h (inr (old e))) ,
        (λ v i → h (push (old v) i)) ,
        λ c p → (λ x → h (inr (new (c , p , x)))) , (λ x i → h (push (new (c , p , x)) i))
      Iso.inv ordinary (w , h , path , cells) (inl a) = w a
      Iso.inv ordinary (w , h , path , cells) (inr (old e)) = h e
      Iso.inv ordinary (w , h , path , cells) (inr (new (c , p , x))) = cells c p .fst x
      Iso.inv ordinary (w , h , path , cells) (push (old v) i) = path v i
      Iso.inv ordinary (w , h , path , cells) (push (new (c , p , x)) i) = cells c p .snd x i
      Iso.sec ordinary _ = refl
      Iso.ret ordinary w i (inl a) = w (inl a)
      Iso.ret ordinary w i (inr (old e)) = w (inr (old e))
      Iso.ret ordinary w i (inr (new (c , p , x))) = w (inr (new (c , p , x)))
      Iso.ret ordinary w i (push (old v) j) = w (push (old v) j)
      Iso.ret ordinary w i (push (new (c , p , x)) j) = w (push (new (c , p , x)) j)

      mapping : Iso (U.Current → Z) (Attached → Z)
      mapping = compIso M.mapping (compIso radial-form (compIso restore-disks (invIso ordinary)))
