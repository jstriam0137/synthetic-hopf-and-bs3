{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.BinarySummary where

open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.FiniteFamilyBound
open import StemThree.TwoPrimaryReadout using (multiply)
import StemSeven.TorsionTransfer as TT

private
  module BinaryControl where
    -- A uniform bound on all kernels with exponent coprime to 45.
    -- The only extra labels over the tripled quotient come from E(15S).
    open import Cubical.Foundations.Prelude hiding (lift)
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
    open import StemThree.GroupImageBound using (kernel-read; extension)
    open import StemThree.BoundTransfers using (group-equiv-bound)
    import StemSeven.TorsionBridge as B

    module On (S G K Q : Group₀) (cg : TT.Comm G)
      (bridge : GroupEquiv G K) (E : GroupHom S G) (p : GroupHom G Q)
      (exact : (x : fst G) → isInKer p x → isInIm E x)
      (cosets : ImageBound 16 (pos 3 ℤ[ Q ]·_)) where

      open B.Along G K cg bridge using (module High; module Stable; module At)
      image : fst S → fst G
      image x = fst E (pos 15 ℤ[ S ]· x)

      module For (d : ℕ) (inv : TT.Inverse d 45) where
        private
          H = High.group d
          incl : GroupHom H G
          incl = fst , makeIsGroupHom λ _ _ → refl
          test = compGroupHom incl (compGroupHom (High.scale 3) p)
          back : fst G → fst G
          back y = pos (fst inv) ℤ[ G ]· y

          abstract
            lift : (x : fst H) → isInKer test x →
              T.∥ Σ[ a ∈ fst S ] back (image a) ≡ fst x ∥₁
            lift (x , e) h = T.map (λ { (a , r) → a ,
              cong back (homPresℤ· E a (pos 15) ∙ cong (pos 15 ℤ[ G ]·_) r
                ∙ sym (multiply G x 15 3)) ∙ snd inv G x e }) (exact _ h)

            measured : ImageBound 16 (fst test)
            measured n f = T.map (λ { (label , sound) → label , λ i j e →
              homPresℤ· p (fst (f i)) (pos 3) ∙ sound i j e
                ∙ sym (homPresℤ· p (fst (f j)) (pos 3)) }) (cosets n (fst p ∘ fst ∘ f))

            both : (m : ℕ) → ImageBound m image → ImageBound (16 · m) (fst incl)
            both m sm = extension incl test {m = 16} {n = m} measured
              (image-via (kernel-read incl test) (back ∘ image) (λ z → lift (fst z) (snd z))
                (image-postcompose image back sm))

        abstract
          high : (m : ℕ) → ImageBound m image → Bound (16 · m) (fst H)
          high m sm n f = T.map (λ { (label , sound) → label , λ i j e →
            kerGroup≡ (High.scale d) (sound i j e) }) (both m sm n f)

          stable : (m : ℕ) → ImageBound m image → Bound (16 · m) (fst (Stable.group d))
          stable m sm = group-equiv-bound (At.equivalence d) (high m sm)

      abstract
        binary : (m : ℕ) → ImageBound m image → Bound (16 · m) (fst (Stable.group 32))
        binary = For.stable 32 (TT.inverse 32 45 5 7 refl)

        binary-full : (m : ℕ) → ImageBound m image → Bound (16 · m) (fst (Stable.group 128))
        binary-full = For.stable 128 (TT.inverse 128 45 37 13 refl)

-- Bounds on the stable and unstable groups from a bound on E(15S)
-- and an annihilator for E(S). No lower-stem computation enters here.
open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StemThree.BoundTransfers using (group-equiv-bound; fin-bound)
open import StemSeven.StableSplit using (Period; along)
open import StemSeven.StableBounds using (pair)

import StemSeven.TorsionBridge as Bridge

module On (S G K Q : Group₀) (cg : TT.Comm G)
  (bridge : GroupEquiv G K) (E : GroupHom S G) (p : GroupHom G Q)
  (exact : (x : fst G) → isInKer p x → isInIm E x)
  (cosets : ImageBound 16 (pos 3 ℤ[ Q ]·_))
  (kernel : (a : fst S) → isInKer E a → pos 2 ℤ[ S ]· a ≡ GroupStr.1g (snd S))
  (down : (x : fst G) → isInIm E (pos 48 ℤ[ G ]· x)) where

  open BinaryControl.On S G K Q cg bridge E p exact cosets public using (image; binary; binary-full)
  open Bridge.Along G K cg bridge using (module Stable)
  module V = GroupStr (snd G)

  Thirty = (x : fst S) → pos 30 ℤ[ G ]· fst E x ≡ V.1g

  abstract
    low : Thirty → Period S 60
    low exp a = multiply S a 2 30 ∙ kernel _ (homPresℤ· E a (pos 30) ∙ exp a)

    high : Thirty → Period G 1440
    high exp x = multiply G x 30 48 ∙ T.rec (V.is-set _ _)
      (λ { (a , r) → cong (pos 30 ℤ[ G ]·_) (sym r) ∙ exp a }) (down x)

    stable : Thirty → Period K 1440
    stable exp = along bridge 1440 (high exp)

  module With (split : GroupEquiv
    (DirProd (ℤGroup/ 5) (DirProd (Stable.group 9) (Stable.group 128))) K) where
    abstract
      size : (m d : ℕ) → ImageBound m image → Bound d (fst (Stable.group 9)) →
        Bound (5 · (d · (16 · m))) (fst K)
      size m d small ternary = group-equiv-bound split
        (pair (fin-bound 5) (pair ternary (binary-full m small)))

      all : ImageBound 4 image → Bound 9 (fst (Stable.group 9)) → Bound 2880 (fst K)
      all = size 4 9

      with-three : ImageBound 4 image → Bound 3 (fst (Stable.group 9)) → Bound 960 (fst K)
      with-three = size 4 3
