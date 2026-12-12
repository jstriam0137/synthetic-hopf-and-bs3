{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.FromThree where

-- Nonvanishing of the relative attaching coefficient suffices for
-- survival of the odd-primary classes. Its exact value is only used
-- on the upper-bound side of the calculation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Int using (ℤ; pos; abs; ·rCancel)
open import Cubical.Data.Nat using (ℕ; snotz)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Relation.Nullary.Base using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; rUnitℤ·)
open import StemThree.FiniteFamilyBound using (Bound; ImageBound)
open import StemSeven.JamesFibre using (Map; Chart)
open import StemSeven.JamesThirdStem using (Third; AtOne; EtaOnto)
open import StemSeven.JamesThirdCell using (Nonzero)
open import StemSeven.JamesInteger using (G; number; bottom; project-hom; vanishes)
open import StemSeven.OddKernel using (Source; module U)
open import StemSeven.PrimePieces using (Odd)
open import StemSeven.Lower using (Upper)
open import StemSeven.Residues using (reduce)
import StemSeven.JamesThirdStem as Small
import StemSeven.JamesCoordinates as Coord
import StemSeven.JamesAttaching as Attach
import StemSeven.JamesKernel as K
import StemSeven.JamesBound as B
import StemSeven.JamesTop as Top
import StemSeven.BottomKernel as Relative

S = π'Gr 9 (S₊∙ 3)
Fifteen = GroupEquiv (ℤGroup/ 15) S

module On (q : Map) (s : Chart q) (e : Third) (one : AtOne q e) (onto : EtaOnto) where
  module C = Coord.On q s 9
  module A = Attach.On q s e one onto
  E : GroupHom S Source
  E = compGroupHom C.E B.Four.suspension
  open A public using (coefficient)
  private
    module H = GroupStr (snd S)
    open IsGroupHom
    fourth = Small.On.fourth-stem q s e one onto
    T₂ = π'Gr 10 Top.J₂.stage
    p = fst A.point

  module Detected (nz : ¬ coefficient ≡ pos 0) where
    private
      abstract
        retract : (v : fst Relative.X) (k : ℤ)
          → k ℤ[ T₂ ]· K.generator ≡ fst B.Four.bottom v
          → isInKer bottom v
        retract v k path = sym equality ∙ cong (_ℤ[ G ]· p) zero
          where
          equality : k ℤ[ G ]· p ≡ fst bottom v
          equality = isInjective→isMono project-hom (K.project-injective fourth)
            (homPresℤ· project-hom p k ∙ cong (k ℤ[ T₂ ]·_) (K.over A.point)
              ∙ path ∙ sym (K.on-bottom v))
          zero : k ≡ pos 0
          zero = ·rCancel coefficient k (pos 0)
            (ℤ·≡· k coefficient ∙ sym (homPresℤ· number p k)
              ∙ cong (fst number) equality ∙ vanishes _ T.∣ v , refl ∣₁
              ∙ sym (ℤ·≡· (pos 0) coefficient)) nz

        bottom-kernel : (v : fst Relative.X) → isInKer B.Four.suspension v → isInKer bottom v
        bottom-kernel v killed = T.rec (GroupStr.is-set (snd G) _ _)
          (λ { (k , path) → retract v k path })
          (K.span (fst B.Four.bottom v) (Top.Real.realize-bottom v ∙ killed))

    abstract
      kernel : (z : fst S) → isInKer E z → pos 2 ℤ[ S ]· z ≡ H.1g
      kernel z null = C.injective _ (cong (fst C.∂)
        (homPresℤ· C.E z (pos 2) ∙ Relative.twice _ (bottom-kernel (fst C.E z) null))
        ∙ pres1 (snd C.∂))

    module From (i : Fifteen) where
      private
        pick : Fin 15
        pick = 1 , tt
        j = GroupEquiv→GroupHom i
        a = fst j pick
        y = fst E a
        apart : (n : ℕ) → pos n ℤ[ Source ]· y ≡ U.1g
          → fst (pos 2 ℤ[ ℤGroup/ 15 ]· (pos n ℤ[ ℤGroup/ 15 ]· pick)) ≡ 0
        apart n r = cong fst (sym (retEq (fst i) _) ∙ cong (invEq (fst i))
          (homPresℤ· j _ (pos 2) ∙ cong (pos 2 ℤ[ S ]·_) (homPresℤ· j pick (pos n))
          ∙ kernel _ (homPresℤ· E a (pos n) ∙ r) ∙ sym (pres1 (snd j))) ∙ retEq (fst i) (0 , tt))
        period : pos 15 ℤ[ S ]· a ≡ H.1g
        period = sym (homPresℤ· j pick (pos 15)) ∙ cong (fst j)
          (toℕ-injective {k = 15} (reduce 14 pick 15)) ∙ pres1 (snd j)
      abstract
        odd : Odd
        odd = y , (sym (homPresℤ· E a (pos 15)) ∙ cong (fst E) period ∙ pres1 (snd E)) ,
          (λ r → snotz (apart 5 r)) , (λ r → snotz (apart 3 r))

  module Calculation (i : Fifteen) (value : abs coefficient ≡ 3) where
    private
      different : ¬ coefficient ≡ pos 0
      different z = snotz (sym value ∙ cong abs z)
      small : Bound 15 (fst S)
      small n g = T.∣ (λ x → invEq (fst i) (g x)) ,
        (λ x y p → sym (secEq (fst i) (g x)) ∙ cong (fst (fst i)) p ∙ secEq (fst i) (g y)) ∣₁
    odd : Odd
    odd = Detected.From.odd different i
    upper : Nonzero → Upper
    upper nz = A.upper nz value small
