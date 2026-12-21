{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProductExponent where

-- Exponents of finite products. Keep powers symbolic when passing
-- through a product so that long tuples of residues stay inexpensive.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ; suc; _·_)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; idGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)

Bound : ℕ → Group₀ → Type₀
Bound n G = (x : fst G) → pos n ℤ[ G ]· x ≡ GroupStr.1g (snd G)

opaque
  cyclic : (m n : ℕ) → Bound (n · suc m) (ℤGroup/ suc m)
  cyclic m n x = multiply (ℤGroup/ suc m) x n (suc m)
    ∙ cong (pos n ℤ[ ℤGroup/ suc m ]·_) (Chart.period m (ℤGroup/ suc m) idGroupEquiv x)
    ∙ rUnitℤ· (ℤGroup/ suc m) (pos n)

  pair : {m : ℕ} {G H : Group₀} → Bound m G → Bound m H → Bound m (DirProd G H)
  pair {m} {G} {H} a b x = ≡-× (homPresℤ· f x (pos m) ∙ a (fst x))
    (homPresℤ· g x (pos m) ∙ b (snd x))
    where
    f : GroupHom (DirProd G H) G
    f = fst , makeIsGroupHom λ _ _ → refl
    g : GroupHom (DirProd G H) H
    g = snd , makeIsGroupHom λ _ _ → refl
