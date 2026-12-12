{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.NineStableBound where

-- The kernel of the 16-fold quotient coordinate on G[27] can
-- be read from S[27]. Doubling a lift removes all kernel ambiguity.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.FiniteFamilyBound
open import StemThree.GroupImageBound using (kernel-read; extension)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.BoundTransfers using (group-equiv-bound)
import StemSeven.TorsionTransfer as TT
import StemSeven.TorsionBridge as B

module On (S G K Q : Group₀) (cs : TT.Comm S) (cg : TT.Comm G)
  (bridge : GroupEquiv G K) (E : GroupHom S G) (p : GroupHom G Q)
  (kernel : (a : fst S) → isInKer E a → pos 2 ℤ[ S ]· a ≡ GroupStr.1g (snd S))
  (exact : (x : fst G) → isInKer p x → isInIm E x)
  (low : Bound 3 (fst (TT.Torsion.group S cs 27)))
  (cosets : ImageBound 3 (pos 16 ℤ[ Q ]·_)) where
  open B.Along G K cg bridge using (module High; module Stable; module At)
  module L = TT.Torsion S cs

  private
    H = High.group 27
    incl : GroupHom H G
    incl = fst , makeIsGroupHom λ _ _ → refl
    test = compGroupHom incl (compGroupHom (High.scale 16) p)
    read : fst (L.group 27) → fst G
    read a = pos 11 ℤ[ G ]· fst E (fst a)
    module U = GroupStr (snd S)

    abstract
      lift : (x : fst H) → isInKer test x →
        T.∥ Σ[ a ∈ fst (L.group 27) ] read a ≡ fst x ∥₁
      lift (x , e) h = T.map (λ { (a , r) → (pos 2 ℤ[ S ]· a , lands a r) ,
        cong (pos 11 ℤ[ G ]·_) (homPresℤ· E a (pos 2)
          ∙ cong (pos 2 ℤ[ G ]·_) r ∙ sym (multiply G x 2 16))
        ∙ snd (TT.inverse 27 32 11 13 refl) G x e }) (exact _ h)
        where
        lands : (a : fst S) → fst E a ≡ pos 16 ℤ[ G ]· x →
          pos 27 ℤ[ S ]· (pos 2 ℤ[ S ]· a) ≡ U.1g
        lands a r = homPresℤ· (L.scale 27) a (pos 2)
          ∙ kernel _ (homPresℤ· E a (pos 27)
            ∙ cong (pos 27 ℤ[ G ]·_) r ∙ homPresℤ· (High.scale 27) x (pos 16)
            ∙ cong (pos 16 ℤ[ G ]·_) e ∙ rUnitℤ· G (pos 16))

      measured : ImageBound 3 (fst test)
      measured n f = T.map (λ { (label , sound) → label , λ i j e →
        homPresℤ· p (fst (f i)) (pos 16) ∙ sound i j e
          ∙ sym (homPresℤ· p (fst (f j)) (pos 16)) }) (cosets n (fst p ∘ fst ∘ f))

      both : ImageBound 9 (fst incl)
      both = extension incl test measured
        (image-via (kernel-read incl test) read (λ z → lift (fst z) (snd z))
          (source-bound read low))

  abstract
    high : Bound 9 (fst H)
    high n f = T.map (λ { (label , sound) → label , λ i j e →
      kerGroup≡ (High.scale 27) (sound i j e) }) (both n f)

    stable : Bound 9 (fst (Stable.group 27))
    stable = group-equiv-bound (At.equivalence 27) high
