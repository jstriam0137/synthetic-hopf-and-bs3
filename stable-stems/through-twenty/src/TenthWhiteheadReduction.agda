{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TenthWhiteheadReduction where

-- Compare the suspension S¹⁰ → ΩS¹¹ one step past the third
-- word. The correction in degree 28 is detected by the triple
-- Whitehead product. Its only possible contribution in degree 29
-- vanishes by coprimality.

open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import RelativeMultiple using (Killed)

private module HopfKernelProjection where
  -- Recover the two exactness estimates at E from a comparison
  -- whose correction has a bounded exponent upstairs and whose
  -- lower correction injects. Only these estimates are needed for
  -- the transfer between the two adjacent odd spheres.

  open import Cubical.Foundations.Prelude hiding (lift)
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.HITs.Susp using (Susp∙)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
  open import Cubical.Homotopy.Group.LES using (module π'LES)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.TorsionTransfer using (module Torsion)
  open import ThreeByThree using (send; Period)
  import LoopHopf
  open IsGroupHom

  module At (X Y : Pointed₀) (n : ℕ) where
    module L = LoopHopf.Between X Y
    A = π'Gr (suc n) X
    B = π'Gr (suc (suc n)) (Susp∙ (typ X))
    C = π'Gr (suc (suc n)) (Susp∙ (typ Y))

    module On (h : L.James) (j : X →∙ π'LES.fib h)
      (triangle : (x : typ X) → fst (fst j x) ≡ fst L.σ x)
      (m : ℕ) (upper : Killed m (π'Gr (suc n) (π'LES.fib j)))
      (lower : isInjective (π'LES.fib→A j n)) where
      module F = π'LES h
      module G = π'LES j
      module R = L.With h j triangle (suc n) using (E; adj; include; project; square)
      open R using (include; E)
      private
        module U = GroupStr (snd A)
        module V = GroupStr (snd (π'Gr (suc n) F.fib))
        g = Torsion.scale A (π'-comm n {A = X}) m

        abstract
          kernel : (x : fst A) → isInKer include x → Period m A x
          kernel x k = T.rec (S.squash₂ _ _) (λ { (v , t) → subst (Period m A) t
            (send {n = m} (G.fib→A (suc n)) v (upper v)) }) (G.Ker-A→B⊂Im-fib→A (suc n) x k)

          agree : (x y : fst A) → fst include x ≡ fst include y → fst g x ≡ fst g y
          agree x y q = GroupTheory.·CancelR A (U.inv (fst g y))
            (cong (fst g x U.·_) (sym (presinv (snd g) y)) ∙ sym (pres· (snd g) x _)
             ∙ kernel (x U.· U.inv y) (pres· (snd include) x _ ∙ cong₂ V._·_ q (presinv (snd include) y)
               ∙ V.·InvR _) ∙ sym (U.·InvR _))

      abstract
        onto : isSurjective include
        onto x = G.Ker-B→fib⊂Im-A→B n x
          (lower _ (G.Im-B→fib⊂Ker-fib→A n _ T.∣ x , refl ∣₁))

        detect : {D : Group₀} (P : GroupHom D A)
          (image : (x : fst A) → isInKer E x → isInIm (compGroupHom P include) (fst include x)) →
          (x : fst A) → isInKer E x → isInIm P (pos m ℤ[ A ]· x)
        detect {D} P image x k = T.map (λ { (v , t) → pos m ℤ[ D ]· v ,
          homPresℤ· P v (pos m) ∙ agree (fst P v) x t }) (image x k)

        exact : (y : fst B) → isInKer (L.H h (suc n)) y → isInIm E y
        exact y k = T.rec T.squash₁ (λ { (w , t) → T.map
          (λ { (x , q) → x , R.square x ∙ cong (Iso.fun R.adj)
            (cong (fst R.project) q ∙ t) ∙ Iso.sec R.adj y }) (onto w) })
          (F.Ker-A→B⊂Im-fib→A (suc n) (Iso.inv R.adj y)
            (sym (Iso.ret (fst (L.Target.adj (suc n))) _) ∙ cong (fst (L.Target.down (suc n))) k
              ∙ pres1 (snd (L.Target.down (suc n)))))

        lift : (r : ℕ) → Killed r C → (y : fst B) → isInIm E (pos r ℤ[ B ]· y)
        lift r exp y = exact _ (homPresℤ· (L.H h (suc n)) y (pos r) ∙ exp _)

private module TenthCorrection where
  -- A nonzero class lost under the comparison S¹⁰ → fib(H₂) forces
  -- the entire cubic correction to be a single line. One dimension
  -- higher the composite with η has periods both two and three.

  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  import Cubical.Foundations.Equiv
  import SyntheticGeometry.Cellular.HomotopyDimension
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
  open import Cubical.Algebra.AbGroup.Base using (AbGroup)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as S
  import Cubical.Data.Empty as Empty
  open import Cubical.Homotopy.Connected
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; hLevelEM)
  open import Cubical.Relation.Nullary using (¬_)
  open import StemSeven.TorsionTransfer using (inverse)
  open import ChosenCharts using (C)
  open import MultipleLift using (Divides)
  open import ThreeByThree using (send)
  open import StablePrecomposition using (module StableRight)
  open import CofibrePowers using (onto)
  open import TenLetterComparison using (James; Agreement)
  open import TenLetterFibre using (X)
  import TenLetterFibre
  import TenLetterGenerator
  import FibreTransgression
  import CyclicFibreCover
  import CubicSeparation
  import TenthCubic
  import FibreLiftingSquare
  open IsGroupHom

  A = π'Gr 27 X

  module On (h : James) (a : Agreement h) where
    open TenLetterFibre.On h a using (module F; module G; j; include; connected; target)
    module M = TenLetterGenerator.On h a using (module L; H; generates)
    module Read = CyclicFibreCover.On 10 13 G.fib using (Vanishes; covers)
    B = π'Gr 28 G.fib
    correction = G.fib→A 27

    private
      module R = FibreTransgression.At.On 10 17 (fst j) (pt F.fib) using (module Test)
      abstract
        cj : isConnectedFun 29 (fst j)
        cj y = T.rec isPropIsContr (λ p → subst (λ u → isConnected 29
          (Cubical.Foundations.Equiv.fiber (fst j) u)) p connected)
          (SyntheticGeometry.Cellular.HomotopyDimension.inhabited
            (isConnectedSubtr 1 9 (isConnectedPath 10 target (pt F.fib) y)))

      module D = TenthCubic.On (fst h) (snd a) (fst j) cj (pt F.fib) using (every)
      abstract
        vanishes : (U : AbGroup ℓ-zero) → Read.Vanishes (EM U 30)
        vanishes U x y r = W.vanishing (D.every U W.class)
          where
          module W = R.Test cj (isConnectedSubtr 4 7 target) (hLevelEM U 30) x y r

      zero : GroupHom A A
      zero = (λ _ → 1π' 28) , makeIsGroupHom (λ _ _ → sym (GroupStr.·IdR (snd A) _))

    module Given (x : fst A) (nonzero : ¬ (x ≡ 1π' 28)) (lost : isInKer include x) where
      private
        outside : ¬ isInIm zero x
        outside = T.rec Empty.isProp⊥ λ { (_ , e) → nonzero (sym e) }
        module D₀ = CubicSeparation.At correction zero include (G.Ker-A→B⊂Im-fib→A 27)
          x outside T.∣ x , pres1 (snd include) ∙ sym lost ∣₁ using (module By)

      abstract
        chart : T.∥ GroupEquiv (C 3) M.H ∥₁
        chart = T.map (λ { (v , t) → D₀.By.chart (M.L.powers v) t }) M.generates

        inject : isInjective correction
        inject z k = T.rec (S.squash₂ _ _) (λ { (v , t) → D₀.By.inject (M.L.powers v) t z k })
          M.generates

        binary : Killed 2 (π'Gr 28 (S₊∙ 28)) → Killed 2 B
        binary small y = T.rec (S.squash₂ _ _) (λ { (w , t) → onto (π'∘∙Hom 28 w) 2 small t y })
          (Read.covers connected chart vanishes)

        vanishes-next : Killed 2 (π'Gr 28 (S₊∙ 28)) →
          (y : fst B) → y ≡ 1π' 29
        vanishes-next small y = sym (snd (inverse 2 3 1 1 refl) B y (binary small y))
          ∙ cong (pos 1 ℤ[ B ]·_) (T.rec (S.squash₂ _ _) (λ { (w , t) → T.rec (S.squash₂ _ _)
            (λ { (v , e) → cong (pos 3 ℤ[ B ]·_) (sym e) ∙ third w v }) (t y) })
            (Read.covers connected chart vanishes)) ∙ rUnitℤ· B (pos 1)
          where
          third : (w : S₊∙ 28 →∙ G.fib) (v : fst (π'Gr 28 (S₊∙ 28))) →
            pos 3 ℤ[ B ]· fst (π'∘∙Hom 28 w) v ≡ 1π' 29
          third w = S.elim (λ _ → S.isSetPathImplicit) λ g →
            send {n = 3} (StableRight.precompose 1 25 g G.fib) S.∣ w ∣₂
              (TenLetterFibre.On.period h a S.∣ w ∣₂)

        square : Killed 2 (π'Gr 28 (S₊∙ 28)) → Divides 3 (G.A→B 28)
        square small = FibreLiftingSquare.At.square 3 27 j
          (λ y → T.∣ y , sym (GroupStr.·IdR (snd B) (pos 3 ℤ[ B ]· y))
            ∙ snd (inverse 2 3 1 1 refl) B y (binary small y) ∣₁) (λ z _ k → inject z k)

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Relation.Nullary using (¬_)
open import StableStems.Range using (module Stem)
open import TenLetterComparison using (James; Agreement)
open import TenLetterFibre using (X)
import TenLetterFibre

import AdjointWhiteheadImage

module J = AdjointWhiteheadImage.At 8
E = suspMapπ'Hom {A = X} 28
P = π'∘∙Hom 28 J.W.w
A = π'Gr 28 X
B = π'Gr 29 (S₊∙ 11)
D = π'Gr 29 (S₊∙ 21)

private
  e = compGroupEquiv (Stem.step 10 6)
    (compGroupEquiv (Stem.step 10 7) (Stem.step 10 8))
  abstract
    onto : isSurjective (GroupEquiv→GroupHom e)
    onto x = T.∣ invEq (fst e) x , secEq (fst e) x ∣₁

module On (h : James) (a : Agreement h) (x : fst TenthCorrection.A)
  (live : ¬ (x ≡ 1π' 28)) (lost : isInKer (TenLetterFibre.On.include h a) x)
  (small : Killed 2 (π'Gr 28 (S₊∙ 28))) where
  open TenLetterFibre.On h a using (module G; j; eighteen)
  private
    abstract
      low : isSurjective (G.A→B 18)
      low y = G.Ker-B→fib⊂Im-A→B 17 y (isContr→isProp eighteen _ _)

    module Compare = J.On h j (λ _ → refl) low using (module Degree)
    module Current = Compare.Degree 27 onto using (kernel)
    module R = TenthCorrection.On.Given h a x live lost using (binary; inject; vanishes-next)
    module S = HopfKernelProjection.At.On X (S₊∙ 20) 27 h j (λ _ → refl) 2 (R.binary small) R.inject
    module Full = HopfKernelProjection.At.On X (S₊∙ 20) 27 h j (λ _ → refl) 1
      (λ v → GroupStr.·IdR (snd (π'Gr 28 G.fib)) v ∙ R.vanishes-next small v) R.inject
      using (detect; exact)
  open Full public using (exact)

  abstract
    boundary : (v : fst A) → isInKer E v → isInIm P v
    boundary v k = subst (isInIm P) (GroupStr.·IdR (snd A) v) (Full.detect P Current.kernel v k)

    detect : (v : fst A) → isInKer E v → isInIm P (pos 2 ℤ[ A ]· v)
    detect = S.detect P Current.kernel

    lifts : Killed 2 D → (y : fst B) → isInIm E (pos 2 ℤ[ B ]· y)
    lifts = S.lift 2
