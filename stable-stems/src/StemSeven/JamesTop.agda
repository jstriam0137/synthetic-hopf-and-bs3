{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.JamesTop where

-- A criterion at the top of the second James stage.  Only the kernel
-- of the top collapse after realization matters.  The collapse itself
-- need not descend to a homomorphism on π₁₂(S⁵).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int using (pos)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (pred-≤-pred)
open import Cubical.Data.Nat.Mod using (<→mod≡id)
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊∙; ptSn)
open import Cubical.HITs.Sn.Multiplication using (join→Sphere)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; isConnectedSuspMap; botᵣ)
open import Cubical.Homotopy.Connected using (isConnectedSuc→isSurjection)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupHom; compSurjective; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ→Fin; isHomℤ→Fin)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·ℤ)
open import StemThree.FiniteFamilyBound using (precompose-surjection)
import StemSeven.JamesCyclicImage as Cyclic
import StemSeven.JamesStage as Stage
import StemSeven.JamesResidual as R
open import StemSeven.JamesThirdStem using (Third)

module J₂ = Stage.At 2
module Real = J₂.InDegree 10
open J₂ using (stage; read)

collapse : stage →∙ S₊∙ 8
fst collapse (P.inl _) = north
fst collapse (P.inr _) = south
fst collapse (P.push j i) = merid (join→Sphere 3 3 j) i
snd collapse = refl

module Top = π'LES collapse
projection = Top.A→B 10
image = compGroupHom Real.realize R.residual
axis = Top.fib→A 10

-- A lift to the homotopy fibre of the top collapse should agree with
-- a bottom class after the word map and two suspensions.
FibreDescent : Type₀
FibreDescent = (x : π' 11 Top.fib) → isInKer image (fst axis x)

-- Reverse length-two words and invert each letter.  Only these two
-- homotopies on the collapse and the word map would be required.
Reversal : Type₀
Reversal = Σ[ r ∈ (stage →∙ stage) ] (collapse ∘∙ r ≡ collapse)
  × ((u : fst stage) → fst read (fst r u) ≡ sym (fst read u))

private
  module W = GroupStr (snd R.C.Q)
  module T = GroupStr (snd (π'Gr 11 (S₊∙ 5)))
  open IsGroupHom

  module Flip (r : stage →∙ stage) (top : collapse ∘∙ r ≡ collapse)
    (letters : (u : fst stage) → fst read (fst r u) ≡ sym (fst read u)) where
    tr = π'∘∙Hom 10 r
    private
      adj : (S₊∙ 11 →∙ stage) → S₊∙ 12 →∙ S₊∙ 5
      adj f = botᵣ {A = S₊∙ 4} 11 (read ∘∙ f)

      inverse : (f : S₊∙ 11 →∙ stage) → adj (r ∘∙ f) ≡ -Π (adj f)
      inverse f k .fst north = north
      inverse f k .fst south = north
      inverse f k .fst (merid a i) = (letters (fst f a) ∙ cong sym (sym
        (cong-∙ (fst (adj f)) (merid a) (sym (merid (ptSn 11)))
          ∙ cong (fst read (fst f a) ∙_) (cong sym (snd (read ∘∙ f)))
          ∙ sym (rUnit _)))) k i
      inverse f k .snd = refl

    abstract
      plus : (x : π' 11 stage) → fst projection (fst tr x) ≡ fst projection x
      plus = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂
        (sym (∘∙-assoc collapse r f) ∙ cong (_∘∙ f) top)

      minus : (x : π' 11 stage) → fst image (fst tr x) ≡ W.inv (fst image x)
      minus x = cong (fst R.residual) (step x) ∙ presinv (snd R.residual) _
        where
        step : (x : π' 11 stage) → fst Real.realize (fst tr x) ≡ T.inv (fst Real.realize x)
        step = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂ (inverse f)

  E₅ = suspMapπ'Hom {A = S₊∙ 5} 7
  E₆ = suspMapπ'Hom {A = S₊∙ 6} 8
  E₇ = suspMapπ'Hom {A = S₊∙ 7} 9
  suspensions = compGroupHom E₅ (compGroupHom E₆ E₇)

  abstract
    onto : isSurjective suspensions
    onto = compSurjective E₅ (compGroupHom E₆ E₇)
      (ST.elim (λ _ → isProp→isSet PT.squash₁) λ f →
        PT.map (λ { (g , p) → ST.∣ g ∣₂ , cong ST.∣_∣₂ p })
          (isConnectedSuc→isSurjection {n = 1} (isConnectedSuspMap 7 4) f))
      (compSurjective E₆ E₇
        (ST.elim (λ _ → isProp→isSet PT.squash₁) λ f →
          PT.map (λ { (g , p) → ST.∣ g ∣₂ , cong ST.∣_∣₂ p })
            (isConnectedSuc→isSurjection {n = 2} (isConnectedSuspMap 8 5) f))
        (ST.elim (λ _ → isProp→isSet PT.squash₁) λ f →
          PT.map (λ { (g , p) → ST.∣ g ∣₂ , cong ST.∣_∣₂ p })
            (isConnectedSuc→isSurjection {n = 3} (isConnectedSuspMap 9 6) f)))

  quotient : GroupHom ℤGroup (ℤGroup/ 24)
  quotient = ℤ→Fin 23 , isHomℤ→Fin 23

  residue : (a : Fin 24) → fst quotient (pos (fst a)) ≡ a
  residue (n , p) = toℕ-injective {k = 24} (<→mod≡id n 24 (<ᵗ→< {n} {24} p))

  module Apply (e : Third) (lower : FibreDescent) where
    from-int = compGroupHom quotient (compGroupHom (GroupEquiv→GroupHom e) suspensions)
    abstract
      kernel : (x : π' 11 stage) → isInKer projection x → isInKer image x
      kernel x p = PT.rec (W.is-set _ _)
        (λ { (y , q) → cong (fst image) (sym q) ∙ lower y })
        (Top.Ker-A→B⊂Im-fib→A 10 x p)

    module A = Cyclic.Argument projection image kernel

    abstract
      square : Reversal → (x : π' 11 stage) → fst image x W.· fst image x ≡ W.1g
      square (r , top , letters) x = cong (fst image x W.·_)
        (A.transfer x (fst D.tr x) (sym (D.plus x)) ∙ D.minus x) ∙ W.·InvR _
        where module D = Flip r top letters

      gives : Reversal → R.TwoCosets
      gives rev = precompose-surjection {m = 2} (fst R.residual) (fst Real.realize)
        (Real.onto (0 , refl)) (A.Given.bound (square rev) 23 (fst from-int (pos 1))
          (λ x → PT.map (λ { (y , p) → fst (invEq (fst e) y) ,
            pred-≤-pred (<ᵗ→< {fst (invEq (fst e) y)} {24} (snd (invEq (fst e) y))) ,
            sym p ∙ factor y }) (onto (fst projection x))))
        where
        factor : (y : π' 8 (S₊∙ 5)) → fst suspensions y ≡
          pos (fst (invEq (fst e) y)) ℤ[ π'Gr 10 (S₊∙ 8) ]· fst from-int (pos 1)
        factor y = sym (cong (fst suspensions) (cong (fst (fst e))
          (residue (invEq (fst e) y)) ∙ secEq (fst e) y))
          ∙ cong (fst from-int) (sym (rUnitℤ·ℤ _)) ∙ homPresℤ· from-int (pos 1) _

two-cosets : Third → FibreDescent → Reversal → R.TwoCosets
two-cosets = Apply.gives
