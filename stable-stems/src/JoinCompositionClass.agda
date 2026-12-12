{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JoinCompositionClass where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool.Base using (false; true)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Nat.Properties using (+-comm)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.Truncation using (propTruncTrunc1Iso)
open import Cubical.Homotopy.Connected using (isConnectedPathP; isConnectedSubtr')
open import Cubical.Homotopy.Group.Base using (π'Gr; -Π)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
import JoinComposition as Compose
open import StableStems.JoinSquareGeometry using (module Square)

private
  module Mark (n m : ℕ) where
    X = S₊∙ (suc (suc n))
    Y = S₊∙ (suc (suc (suc m)))
    abstract
      path : (f g : X →∙ Y) → fst f ≡ fst g → ST.∣ f ∣₂ ≡ ST.∣ g ∣₂
      path f g p = T.rec (ST.squash₂ _ _) (λ q → cong ST.∣_∣₂ (ΣPathP (p , q)))
        (Iso.inv propTruncTrunc1Iso (fst (isConnectedSubtr' (suc m) 1
          (isConnectedPathP (suc (suc m)) {A = λ i → p i (pt X) ≡ pt Y}
            (isConnectedPathSⁿ (suc (suc m)) (fst g (pt X)) (pt Y)) (snd f) (snd g)))))
      reflects : (f : X →∙ Y) → fst (-Π f) ≡ fst f ∘ invSphere
      reflects f = funExt (λ { north → refl ; south → refl ; (merid a i) → refl })
        ∙ funExt (λ x → cong (fst f) (invSphere'≡ x))

mark-path = Mark.path

module For (f : S₊ 8 → S₊ 5) where
  module S = Square f
  module C = Compose.For f
  private
    G = π'Gr 16 (S₊∙ 11)
    module G = GroupStr (snd G)
    y = ST.∣ S.pointed ∣₂
    v = ST.∣ C.composite ∣₂
    abstract
      invariant : G.inv y ≡ y
      invariant = GroupTheory.·CancelR G y (G.·InvL y ∙ sym
        (sym (cong (y G.·_) (G.·IdR y)) ∙ S.twice))
  abstract
    agrees : y ≡ v
    agrees = T.rec (G.is-set _ _) (λ
      { (false , p) → Mark.path 15 8 S.pointed C.composite p
      ; (true , p) → sym invariant ∙ cong G.inv
          (Mark.path 15 8 S.pointed (-Π C.composite) (p ∙ sym (Mark.reflects 15 8 C.composite)))
          ∙ GroupTheory.invInv G v }) C.signed
    twice-composite : pos 2 ℤ[ G ]· v ≡ G.1g
    twice-composite = cong (pos 2 ℤ[ G ]·_) (sym agrees) ∙ S.twice
