{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EvenHopfCorrection where

-- For a cyclic Hopf target of even order, one kernel class
-- realizing twice the generator suffices to correct every even reading.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Nat using (ℕ; suc; _·_; ·-comm)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.Data.Sum as Sum using (_⊎_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.CyclicPower using (module Generated)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StableStems.TwoValues using (module Pair)
open IsGroupHom

open import Cubical.Data.Sigma using (_×_)
import CyclicInvolutionLine

module At {G : Group₀} (c : Comm G) (n m : ℕ)
    (e : GroupEquiv (ℤGroup/ suc n) G) (s : 2 · suc m ≡ suc n) where
  module L = CyclicInvolutionLine.At c n (suc m) e s
  open L using (module C; module A)
  t = Torsion.scale G c (suc m)
  double = pos 2 ℤ[ G ]· C.generator

  abstract
    two : (x : fst G) → isInKer L.L.scale (fst t x)
    two x = sym (multiply G x 2 (suc m)) ∙ cong (λ j → pos j ℤ[ G ]· x) s ∙ C.period x

    even : (x : fst G) → isInKer t x → Σ[ k ∈ ℕ ] pos k ℤ[ G ]· double ≡ x
    even x p =
      let v , q = C.divide m 2 (·-comm (suc m) 2 ∙ s) x p
          k = fst (invEq (fst e) v)
          f = Torsion.scale G c k
      in k , homPresℤ· f C.generator (pos 2) ∙ cong (pos 2 ℤ[ G ]·_) (C.generates v) ∙ q

  parity : GroupHom G L.L.group
  fst parity x = fst t x , two x
  snd parity = makeIsGroupHom λ x y → kerGroup≡ L.L.scale (pres· (snd t) x y)

  module For {X Y : Group₀} (E : GroupHom X Y) (H : GroupHom X G)
    (w : fst X) (killed : isInKer E w)
    (twice : T.∥ Σ[ j ∈ ℤ ] j ℤ[ G ]· fst H w ≡ double ∥₁) where
    abstract
      correct : (x : fst G) → isInKer t x →
        T.∥ Σ[ v ∈ fst X ] isInKer E v × (fst H v ≡ x) ∥₁
      correct x z = T.map (λ { (k , q) →
        let l , p = even x z
            u = k ℤ[ X ]· w
        in pos l ℤ[ X ]· u ,
          (homPresℤ· E u (pos l) ∙ cong (pos l ℤ[ Y ]·_)
            (homPresℤ· E w k ∙ cong (k ℤ[ Y ]·_) killed ∙ rUnitℤ· Y k) ∙ rUnitℤ· Y (pos l)) ,
          (homPresℤ· H u (pos l) ∙ cong (pos l ℤ[ G ]·_) (homPresℤ· H w k ∙ q) ∙ p)
        }) twice
