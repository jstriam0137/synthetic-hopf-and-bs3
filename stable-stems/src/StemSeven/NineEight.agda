{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.NineEight where

-- The last possible difference on CP⁴ factors through a sphere.
-- Its attaching composite is annihilated by two, for every basepoint.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Int using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; isSurjectiveSuspMap)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import SuspendedEtaChain using (four-three-square)

private
  K : ℕ → Type₀
  K n = (x : π' (3 + n) (S₊∙ (2 + n))) →
    pos 2 ℤ[ π'Gr (2 + n) (S₊∙ (2 + n)) ]· x ≡ 1π' (3 + n)
  base : K 1
  base x = cong (·π' 3 x) (π'-rUnit 3 x) ∙ four-three-square x

  up : (n : ℕ) → K n → (x : π' (4 + n) (S₊∙ (3 + n))) →
    pos 2 ℤ[ π'Gr (3 + n) (S₊∙ (3 + n)) ]· x ≡ 1π' (4 + n)
  up n e x = T.rec (ST.squash₂ _ _) (λ { (a , p) →
    cong (pos 2 ℤ[ π'Gr (3 + n) (S₊∙ (3 + n)) ]·_) (sym p)
    ∙ sym (homPresℤ· E a (pos 2)) ∙ cong (fst E) (e a) ∙ IsGroupHom.pres1 (snd E) })
    (isSurjectiveSuspMap n x)
    where
    E = suspMapπ'Hom {A = S₊∙ (2 + n)} (2 + n)

abstract
  two : (x : π' 9 (S₊∙ 8)) → pos 2 ℤ[ π'Gr 8 (S₊∙ 8) ]· x ≡ 1π' 9
  two = up 5 (up 4 (up 3 (up 2 (up 1 base))))

  any : (b : S₊ 8) (x : π' 9 (S₊ 8 , b)) → pos 2 ℤ[ π'Gr 8 (S₊ 8 , b) ]· x ≡ 1π' 9
  any b x = Tr.rec (isProp→isSet (ST.squash₂ _ _)) (λ p → subst F p two x)
    (fst (isConnectedPath 2 (isConnectedSubtr 3 6 (sphereConnected 8)) (ptSn 8) b))
    where
    F : S₊ 8 → Type₀
    F a = (v : π' 9 (S₊ 8 , a)) → pos 2 ℤ[ π'Gr 8 (S₊ 8 , a) ]· v ≡ 1π' 9
