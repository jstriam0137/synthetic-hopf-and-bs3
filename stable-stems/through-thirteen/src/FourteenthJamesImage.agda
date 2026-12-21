{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FourteenthJamesImage where

-- Exactness converts the previous injectivity of E₆ into a
-- surjective James invariant in the next degree. Its second
-- coordinate can be removed without changing stabilization.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_; ≡-×)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; invGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import FourteenthDescent using (Stable)
open import FourteenthOctonion using (A₇; from-seven)
open import SevenRestriction using (encode; u; one; letter)
open import SevenFibreHopf using (H)
open import SuspensionComposition using (iterate; module Post)
open import EighthClassification using (C₂; Klein; eighth-stem)
import JamesCupLift
private module Cup = JamesCupLift.At 4
open IsGroupHom
open ST using (∣_∣₂)

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Algebra.Group.Morphisms using (isInjective; isSurjective)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import SevenFibreHopf using (module Source; module Target)
open import ThirteenBottomComplete using (module Five)
open import FourteenthSixDescent using (A₆; E₆)
import FourteenthSixDescent as D
import FourteenthHopfAxis as Axis
import SixthKernelEpsilon
import SixthOnto
import SixthFibre
import StemSeven.TorsionTransfer as Transfer

from-six = compGroupHom E₆ from-seven
private
  module A = GroupStr (snd A₇)
  module B = GroupStr (snd Stable)
  module K = GroupStr (snd Klein)
  triple = Transfer.Torsion.scale Stable (π'-comm 28 {A = S₊∙ 16}) 3
  e = eighth-stem 3

module At (h : Cup.James) (p : Cup.Agreement encode u h) where
  module M = SixthOnto.At h p
  module F = SixthFibre.On.F h p
  james = H h 19
  coords = compGroupHom james (GroupEquiv→GroupHom (invGroupEquiv e))
  read : GroupHom A₇ C₂
  read = compGroupHom coords (fst , makeIsGroupHom (λ _ _ → refl))
  bit = fst read

  private
    abstract
      mono : isInjective M.project
      mono v q = T.rec (ST.squash₂ _ _) (λ { (x , r) → sym r
        ∙ cong (fst M.include) (SixthKernelEpsilon.injective Five.zero x
          (M.square x ∙ cong (fst (Source.up 18)) (cong (fst M.project) r ∙ q)
            ∙ pres1 (snd (Source.up 18)))) ∙ pres1 (snd M.include) }) (M.lift-include v)

      boundary : (y : fst (π'Gr 20 (S₊∙ 13))) → isInKer (F.B→fib 18) (fst (Target.down 19) y)
      boundary y = mono _ (F.Im-B→fib⊂Ker-fib→A 18 _ T.∣ fst (Target.down 19) y , refl ∣₁)

  abstract
    onto : isSurjective james
    onto y = T.map (λ { (v , t) → fst (Source.up 19) v ,
      cong (fst (Target.up 19)) (cong (fst (F.A→B 19))
        (Iso.ret (fst (Source.adj 19)) v) ∙ t) ∙ Iso.sec (fst (Target.adj 19)) y })
      (F.Ker-B→fib⊂Im-A→B 18 (fst (Target.down 19) y) (boundary y))

    axis : fst coords Axis.axis ≡ ((0 , tt) , (1 , tt))
    axis = cong (invEq (fst e)) (Axis.detected h p) ∙ retEq (fst e) _

    lift-first : isInIm coords ((1 , tt) , (0 , tt))
    lift-first = T.map (λ { (x , q) → x , cong (invEq (fst e)) q ∙ retEq (fst e) _ })
      (onto (fst (fst e) ((1 , tt) , (0 , tt))))

  private
    same : (i : fst C₂) → Σ[ a ∈ fst A₇ ] isInKer from-seven a × (fst coords a ≡ ((0 , tt) , i))
    same = ℤ/2-elim {A = λ i → Σ[ a ∈ fst A₇ ] isInKer from-seven a × (fst coords a ≡ ((0 , tt) , i))}
      (A.1g , pres1 (snd from-seven) , pres1 (snd coords)) (Axis.axis , Axis.killed , axis)

    abstract
      remove : (x a : fst A₇) → isInKer from-seven a → fst coords a ≡ fst coords x →
        isInIm from-six (fst triple (fst from-seven x))
      remove x a k t = T.map (λ { (z , r) → z , cong (fst from-seven) r
        ∙ homPresℤ· from-seven y (pos 3)
        ∙ cong (fst triple) (pres· (snd from-seven) x (A.inv a)
          ∙ cong (fst from-seven x B.·_) (presinv (snd from-seven) a
            ∙ cong B.inv k ∙ GroupTheory.inv1g Stable) ∙ B.·IdR _) })
        (D.At.triple h p y death)
        where
        y : fst A₇
        y = x A.· A.inv a
        death : isInKer james y
        death = sym (secEq (fst e) (fst james y))
          ∙ cong (fst (fst e)) (pres· (snd coords) x (A.inv a)
            ∙ cong (fst coords x K.·_) (presinv (snd coords) a ∙ cong K.inv t)
            ∙ K.·InvR _) ∙ pres1 (snd e)

  abstract
    descend : (x : fst A₇) → bit x ≡ (0 , tt) →
      isInIm from-six (pos 3 ℤ[ Stable ]· fst from-seven x)
    descend x q = let a , k , t = same (snd (fst coords x))
      in remove x a k (t ∙ ≡-× (sym q) refl)
