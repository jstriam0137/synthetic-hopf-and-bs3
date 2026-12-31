{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenThirdUpper where

-- The two James coordinates leave at most the single bit z,
-- on every subgroup killed by a power of two.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin using (Fin; factorEquiv; fzero; fone)
open import Cubical.Data.Fin.Arithmetic using (+ₘ-comm)
open import Cubical.Foundations.Equiv using (invEquiv)
open import Cubical.Data.Sigma using (≡-×)
import Cubical.Data.Sum.Base as Sum
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.FiniteFamilyBound using (Bound; source-bound; isPropBound)
open import StemThree.BoundTransfers using (fin-bound; equivalence-bound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import SplitKernel using (Klein)
open import KleinByKlein using (two)
open import BinaryBounds using (Upper; Image; module Along)
open import ReflectingJamesReadout using (james; comparison)
open import JamesTest using (Agreement)
open import NineteenThirdTransition using (G; p; q; z; Cases; Correction)
open import NineteenThirdJames using (Y; read; module At)
open import PlaneExchange using (b)
import ThirdEtaAction as Eta
import BinaryExponent
open IsGroupHom

c = π'-comm 20 {A = S₊∙ 3}
module Bit = Torsion G c 4
Incoming = (v : fst Y) → Period 24 Y v

private
  comm : Comm Klein
  comm (i , j) (x , y) = ≡-× (+ₘ-comm i x) (+ₘ-comm j y)
  module B = Along c comm read using (extend)

  axis : Fin 2 → fst G
  axis (0 , _) = 1π' 22
  axis (1 , _) = z
  axis (2 , ())

  abstract
    small : Bound 4 (fst Klein)
    small = equivalence-bound (invEquiv (factorEquiv {2} {2})) (fin-bound 4)
    image : Image 4 c read
    image r n f = small n (λ i → fst read (fst (f i)))
    two-bit : (i : Fin 2) → Period 2 G (axis i)
    two-bit (0 , _) = rUnitℤ· G (pos 2)
    two-bit (1 , _) = Eta.At.two 20 (fst p b)
    two-bit (2 , ())

module Given (fix : Correction) (cases : Cases) (order : Incoming) where
  private
    module On (r : Agreement james) = At.With r fix order
    abstract
      kernel : (n : ℕ) (x : fst G) → Period (2 ^ n) G x → isInKer read x →
        T.∥ Σ[ i ∈ Fin 2 ] axis i ≡ x ∥₁
      kernel n x t e = T.rec T.squash₁ (λ r → T.rec T.squash₁ (λ { (v , q) →
        T.map (Sum.rec (λ u → fzero , sym u ∙ q) (λ u → fone , sym u ∙ q))
          (cases v) }) (On.project₂ r n x t e)) comparison

  abstract
    upper : Upper {G} 8 c
    upper = B.extend 4 2 axis image kernel (source-bound axis (fin-bound 2))

    reduced : (n : ℕ) (x : fst G) → Period (2 ^ n) G x → Period 4 G x
    reduced n x t = multiply G x 2 2 ∙ T.rec (ST.squash₂ _ _) (λ { (i , e) →
      cong (pos 2 ℤ[ G ]·_) (sym e) ∙ two-bit i })
      (kernel n (pos 2 ℤ[ G ]· x)
        (BinaryExponent.commute G (2 ^ n) 2 x ∙ cong (pos 2 ℤ[ G ]·_) t ∙ rUnitℤ· G (pos 2))
        (homPresℤ· read x (pos 2) ∙ two _))
