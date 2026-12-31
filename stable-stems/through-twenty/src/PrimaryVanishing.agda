{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PrimaryVanishing where

-- A lifting square for multiplication by p carries the absence of
-- p-torsion forward. This also applies to every power of p.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _^_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import ThreeByThree using (Period)
open import MultipleLift using (Divides; module By)
open import StemThree.TwoPrimaryReadout using (multiply)
import TorsionLifts

Free : ℕ → Group₀ → Type₀
Free p G = (x : fst G) → Period p G x → x ≡ GroupStr.1g (snd G)

module At (p : ℕ) where
  abstract
    along : {G H : Group₀} (f : GroupHom G H) → Divides p f → Free p G → Free p H
    along {G} {H} f t u x a = T.rec (GroupStr.is-set (snd H) _ _) (λ { (v , q , r) → sym r
      ∙ cong (fst f) (u v q) ∙ IsGroupHom.pres1 (snd f) })
      (TorsionLifts.lift f p t x a)

    via : {G H : Group₀} → GroupEquiv G H → Free p G → Free p H
    via e = along (GroupEquiv→GroupHom e) (By.equivalence p e)

    powers : {G : Group₀} → Free p G → (k : ℕ) → Free (p ^ k) G
    powers {G} u zero x a = sym (GroupStr.·IdR (snd G) x) ∙ a
    powers {G} u (suc k) x a = powers u k x (u _
      (sym (multiply G x p (p ^ k)) ∙ a))
