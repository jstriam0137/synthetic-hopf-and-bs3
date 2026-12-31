{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimLocalizedBound where

-- The two axes give nine labels on π₂₀ of the product model at three.
-- Injectivity of their projection in the relative fibre is tested
-- against the nine observed images on S⁴.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T

private module SaturatedCover where
  -- Assemble the comparison and its projection in an exact row.
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Data.Nat using (ℕ; suc; zero; _·_)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemSeven.TorsionTransfer using (Comm; module Torsion)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import ThreeByThree using (send; Period)
  open import StemThree.FiniteFamilyBound
  open import RelativeMultiple using (Divisible; Killed)
  open IsGroupHom
  open import PrimeTransfer using (Reduced)
  open import PrimaryVanishing using (Free)
  open import SaturatedKernel using (Part; Hits; DividesKernel; module At)

  module Via {D A C L B : Group₀} (a : Comm A) (b : Comm B)
    (i : GroupHom D A) (q : GroupHom A C) (k : GroupHom C L)
    (earlier : (x : fst A) → isInKer q x → isInIm i x)
    (zero-q : (z : fst C) → isInIm q z → isInKer k z)
    (later : (z : fst C) → isInKer k z → isInIm q z)
    (previous : Free 3 L) (relative : Divisible 3 C)
    (six : Killed 6 D) (f : GroupHom A B) (r : Reduced 3 B)
    (h : Hits 9 3 f) (upper : Bound 9 (Part 3 D)) where
    private
      module A = GroupStr (snd A)
      module C = GroupStr (snd C)
      module D = GroupStr (snd D)
      s = Torsion.scale A a 3
      module P = At 9 3 a b f r h (Part 3 D) upper (fst i ∘ fst)
        (λ v → send {n = 3} i (fst v) (snd v)) using (module Via; Decomposition)

      abstract
        four : (w : fst D) → Period 3 D (pos 4 ℤ[ D ]· w)
        four w = sym (multiply D w 3 4) ∙ multiply D w 2 6
          ∙ cong (pos 2 ℤ[ D ]·_) (six w) ∙ rUnitℤ· D (pos 2)

        cover : P.Decomposition
        cover x = T.rec T.squash₁ (λ { (v , t) → T.rec T.squash₁
          (λ { (y , p) → adjust y (homPresℤ· q y (pos 3) ∙ cong (pos 3 ℤ[ C ]·_) p ∙ t) })
          (later v (previous _ (sym (homPresℤ· k v (pos 3)) ∙ cong (fst k) t
            ∙ zero-q _ T.∣ x , refl ∣₁))) }) (relative (fst q x))
          where
          adjust : (y : fst A) → fst q (fst s y) ≡ fst q x →
            T.∥ Σ[ d ∈ Part 3 D ] Σ[ z ∈ fst A ] fst i (fst d) A.· fst s z ≡ x ∥₁
          adjust y p = T.map (λ { (w , t) → (pos 4 ℤ[ D ]· w , four w) , A.inv (fst i w) A.· y ,
            cong₂ A._·_ (pres· (snd i) w _ ∙ cong (fst i w A.·_) (homPresℤ· i w (pos 3)))
              (pres· (snd s) _ y ∙ cong (A._· fst s y) (presinv (snd s) _))
            ∙ A.·Assoc _ _ _ ∙ cong (A._· fst s y)
              (sym (A.·Assoc _ _ _) ∙ cong (fst i w A.·_) (A.·InvR _) ∙ A.·IdR _ ∙ t)
            ∙ sym (A.·Assoc _ _ _) ∙ cong (x A.·_) (A.·InvL _) ∙ A.·IdR _ })
            (earlier (x A.· A.inv (fst s y)) (pres· (snd q) _ _
              ∙ cong (fst q x C.·_) (presinv (snd q) _ ∙ cong C.inv p) ∙ C.·InvR _))

    abstract
      divide : DividesKernel 3 f
      divide = P.Via.divide cover (D.1g , rUnitℤ· D (pos 3)) (pres1 (snd i))

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.JamesReading using (module M)
import StemSeven.JamesStage as Stage
open import HopfKernel.AttachmentKernel using (post-injective)
open import RimProductMap using (module A)
open import RimLocalizedProduct using (Model; Chart; connected; exists)
open import ChosenCharts using (C; K; P; module All)
open import PeriodCharts using (period; along; both)
open import PrimaryVanishing using (Free)
open import PrimeTransfer using (Reduced)
open import RelativeMultiple using (Killed; Divisible)
open import ThreeByThree using (send)
open import SaturatedKernel using (Hits; DividesKernel)
open import FibreCohomology using (fibre; down)
import MultipleDetection
import ProductJoint
import TernaryNineBound as Bound
import RimProjection
import TwelfthIntegral
import ThirteenOctonionic
import TenthUnstable

open IsGroupHom

F = M.Q.fib
U = π'Gr 19 (S₊∙ 4)
p = M.Q.fib→A 19

private
  module J = Stage.At 8 using (module InDegree; bottom; stage)
  product : Model →∙ (S₊ 7 × typ J.stage , north , pt J.stage)
  product = A.join , λ i → north , snd J.bottom i
  module X (n : ℕ) where
    module V = ProductJoint.At n {X = S₊∙ 7} {J.stage}
      (isConnectedSubtr 3 5 (sphereConnected 7)) (isConnectedSubtr 3 8 A.z) product
      using (first; joint; second)

    module Given (e : GroupEquiv (π'Gr n J.stage) (π'Gr (ℕ.suc n) (S₊∙ 11))) where
      first = V.first
      second = compGroupHom V.second (GroupEquiv→GroupHom e)
      abstract
        joint : isConnectedFun (ℕ.suc n Cubical.Data.Nat.+ 2) A.join → Bound.Separates first second
        joint c x y l r = V.joint (post-injective n product c) x y l
          (sym (retEq (fst e) _) ∙ cong (invEq (fst e)) r ∙ retEq (fst e) _)

  module At19 = X.Given 18 (J.InDegree.equiv 18 (9 , refl)) using (joint; second)
  module At20 = X.Given 19 (J.InDegree.equiv 19 (8 , refl)) using (first; joint; second)
  module Primary = Bound.At At20.first At20.second
    (At20.joint (isConnectedFunSubtr 22 4 _ A.full)) ThirteenOctonionic.twenty-seven TenthUnstable.twenty-one-eleven
    using (bound; period-six)
  module Earlier = All RimProjection.complete using (nine)

  abstract
    two : Killed 2 (π'Gr 19 (S₊∙ 11))
    two = along 2 (Earlier.nine 0) (both {C 2} {K} 2 (period 1 1)
      (both 2 (period 1 1) (period 1 1)))

    previous : Free 3 (π'Gr 18 Model)
    previous x t = At19.joint (isConnectedFunSubtr 21 5 _ A.full) x _
      (isContr→isProp TwelfthIntegral.seven _ _) (sym (L.·IdR _) ∙ cong (L._·_ _) (sym (two _))
        ∙ send {n = 3} At19.second x t ∙ sym (pres1 (snd At19.second)))
      where module L = GroupStr (snd (π'Gr 19 (S₊∙ 11)))

  module At (j : Chart) where
    f = fst j
    module Q = π'LES f
    module V = MultipleDetection.By.On 3 Q.fib (fst (snd j) (pt F)) using (module L; vanishing)
    abstract
      relative : Divisible 3 (π'Gr 18 Q.fib)
      relative = V.L.At.divide 16 (V.vanishing 16 (λ E k → down E 19 (down E 20 (fibre (fst f)
        (isConnectedSubtr 3 5 connected) E 21 (isEquiv→isEmbedding (snd (snd j) E k)) (pt F)))))

      divide : Reduced 3 U → Hits 9 3 p → DividesKernel 3 p
      divide r h = SaturatedCover.Via.divide (π'-comm 18 {A = F}) (π'-comm 18 {A = S₊∙ 4})
        (Q.A→B 19) (Q.B→fib 18) (Q.fib→A 18)
        (Q.Ker-B→fib⊂Im-A→B 18) (Q.Im-B→fib⊂Ker-fib→A 18) (Q.Ker-fib→A⊂Im-B→fib 18)
        previous relative Primary.period-six p r h Primary.bound

abstract
  divide : Reduced 3 U → Hits 9 3 p → DividesKernel 3 p
  divide r h x q = T.rec T.squash₁ (λ j → At.divide j r h x q) exists

  period-six : Killed 6 (π'Gr 19 Model)
  period-six = Primary.period-six
