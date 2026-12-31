{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenSeventhDouble where

-- The extra rim direction dies modulo three after double
-- suspension. Consequently the E²-image from S⁷ in degree
-- 25 is generated modulo three by E⁴ from S⁵.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)

private module SixthRightWitness where
  -- Compare ⟨x, α₁, 3⟩ with ⟨α₁, α₁, 3⟩ via the James boundary.
  -- A common right nullhomotopy makes the difference a triple.
  -- A factor of 32 then returns that difference to the same axis.

  open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import PrimaryVanishing using (Free)
  open import SixthRimBase using (module M)

  private module SixthRightOrigin where
    -- The composite vα₁ on the relative fibre lifts to ΩJ₂.
    -- Its projection to S⁶ vanishes because pv has order dividing
    -- three and π₁₆(S⁶) has a cyclic ternary component of order nine.
    open import Cubical.HITs.Sn.Base using (S₊∙)
    open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom)
    open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
    open import Cubical.Algebra.Group.Subgroup using (kerGroup)
    open import StemSeven.Cyclic120 using (module Chart)
    open import StemSeven.TorsionTransfer using (inverse)
    open import ThreeByThree using (send; Period)
    open import TenthComplete using (module Lower)
    open import SixthTripleDivision using (sixth)
    open import SixthStageGenerator using (Axis; F)
    open import SixthRightBasis using (d; a)
    open import BetaOne as B using (α₁)
    import JamesInvariant
    import StemSeven.EtaPre as Pre
    open IsGroupHom

    V = π'Gr 18 F
    U = π'Gr 19 M.stage
    H = π'Gr 15 (S₊∙ 6)
    K = π'Gr 18 (S₊∙ 6)
    W = π'Gr 22 M.stage
    p = M.Q.fib→A 15
    q = M.Q.fib→A 18
    E = suspMapπ'Hom {A = S₊∙ 6} 15
    pre = Pre.With.At.by a M.stage
    module R = M.InDegree 19
    module L = JamesInvariant.Loop.On.At M.bottom 18
    module D = M.InDegree 15

    open import FourteenOctonionKernel using (E²)
    open import FourteenFifthBounds using (nine)
    Origin : Axis → fst U → Type₀
    Origin v x = (fst L.δ x ≡ ∣ v ∘∙ d ∣₂) × isInKer pre x × isInKer E² (fst R.realize x)

    private
      include : GroupHom (kerGroup E) H
      include = fst , makeIsGroupHom (λ _ _ → refl)
      source = Pre.With.At.by (α₁ 10) (S₊∙ 6)
      project : F →∙ S₊∙ 6
      project = fst , refl

      abstract
        small : (v : Axis) → Period 3 H (fst p ∣ v ∣₂)
        small v = sym (homPresℤ· include (w , t) (pos 3))
          ∙ cong fst (Chart.period 2 _ Lower.kernel-chart (w , t))
          where
          w : fst H
          w = fst p ∣ v ∣₂
          t : isInKer E w
          t = sym (D.realize-bottom w)
            ∙ cong (fst D.realize) (M.Q.Im-fib→A⊂Ker-A→B 15 _ T.∣ ∣ v ∣₂ , refl ∣₁)
            ∙ pres1 (snd D.realize)

        right-three : (x : fst H) → Period 3 K (fst source x)
        right-three = S.elim (λ _ → S.isSetPathImplicit) λ f →
          send {n = 3} (π'∘∙Hom 18 f) _ (cong (pos 3 ℤ[ π'Gr 18 (S₊∙ 16) ]·_) (B.step 10) ∙ B.three 11)

        killed : (v : Axis) → isInKer q ∣ v ∘∙ d ∣₂
        killed v = T.rec (S.squash₂ _ _) (λ { (w , t) →
          cong ∣_∣₂ (sym (∘∙-assoc project v d))
            ∙ cong (fst (π'∘∙Hom 18 (project ∘∙ v))) (sym (B.step 10))
            ∙ cong (fst source) (sym t) ∙ homPresℤ· source w (pos 3) ∙ right-three w })
          (sixth _ (small v))

        zero : Free 3 W → (x : fst U) → isInKer pre x
        zero old = S.elim (λ _ → S.isSetPathImplicit) λ f → old _
          (send {n = 3} (π'∘∙Hom 22 f) _
            (cong (pos 3 ℤ[ π'Gr 22 (S₊∙ 20) ]·_) (B.step 14) ∙ B.three 15))

        adjust : Free 3 W → (v : Axis) (x : fst U) → fst L.δ x ≡ ∣ v ∘∙ d ∣₂ →
          Origin v (pos 64 ℤ[ U ]· x)
        adjust old v x t =
          (homPresℤ· L.δ x (pos 64) ∙ cong (pos 64 ℤ[ V ]·_) t
            ∙ sym (GroupStr.·IdR (snd V) _) ∙ snd (inverse 3 64 1 21 refl) V _
              (send {n = 3} (π'∘∙Hom 18 v) _ (B.three 11))) ,
          zero old _ ,
          (cong (fst E²) (homPresℤ· R.realize x (pos 64)) ∙ homPresℤ· E² _ (pos 64) ∙ nine _)

    abstract
      obtain : Free 3 W → (v : Axis) → T.∥ Σ[ x ∈ fst U ] Origin v x ∥₁
      obtain old v = T.map (λ { (x , e) → _ , adjust old v x e }) (L.exact-next _ (killed v))

  open import Cubical.Foundations.HLevels using (isPropΠ)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Empty using (isProp⊥)
  open import Cubical.HITs.Sn using (S₊∙)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
  open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom)
  open import StemSeven.TorsionTransfer using (module Torsion)
  open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary)
  open import HigherStems.SuspendedDegree using (suspended-source-degree)
  open import PrimaryHeight using (powers)
  open import FourteenOctonionKernel using (E²)
  open import SixthStageGenerator using (module R; Axis; Marked; F; V; K; Primitive; δ)
  open import SixthStageBottom using (Z)
  open SixthRightOrigin using (U; W; Origin; obtain)
  open import SixthRightBasis using (a; b; d; module L; basis)
  open import SixthRightRealization using
    (Input; First; module Bracket; module J; up; module At)
  import StemSeven.EtaPre as Pre
  import ScalarDivision
  import EtaAdjointBoundary
  import TodaFixedRight
  open IsGroupHom

  Witness : Axis → Type₀
  Witness v = Σ[ f ∈ First ] Σ[ y ∈ fst Z ] Σ[ z ∈ fst K ]
    Primitive z × (fst δ (pos 32 ℤ[ Z ]· y) ≡ fst (π'∘∙Hom 22 v) z) ×
      isInKer E² ∣ f ∣₂ × Bracket.Member f (fst R.realize y)

  private
    module X = GroupStr (snd V)
    module Y = GroupStr (snd K)
    module P = ScalarDivision.At K (π'-comm 21 {A = S₊∙ 16}) 3
    scale = Torsion.scale V (π'-comm 21 {A = F}) 32
    r = boundary M.bottom
    pre = Pre.With.At.by b F
    down = GroupIso→GroupHom (J.adj 21)

    adjust : fst K → fst K → fst K
    adjust z w = fst P.P w Y.· (pos 32 ℤ[ K ]· z)

    abstract
      triple : (x : fst V) → fst pre x ≡ pos 3 ℤ[ V ]· x
      triple = S.elim (λ _ → S.isSetPathImplicit) (suspended-source-degree 21 3)

      prim : (z w : fst K) → Primitive z → Primitive (adjust z w)
      prim z w p u e = T.rec isProp⊥ (λ { (v , t) → p v (sym t) })
        (P.drop 32 2 21 refl z T.∣ Y.inv w Y.· u ,
          pres· (snd P.P) _ _ ∙ cong₂ Y._·_ (presinv (snd P.P) _) (sym e)
            ∙ Y.·Assoc _ _ _ ∙ cong (Y._· _) (Y.·InvL _) ∙ Y.·IdL _ ∣₁)

      pull : (v : Axis) (x : Input) → Origin v ∣ x ∣₂ → T.∥ At.U.LeftNull x ∥₁
      pull v x o = Iso.fun S.PathIdTrunc₀Iso
        (sym (EtaAdjointBoundary.With.down a M.stage ∣ x ∣₂)
          ∙ cong (fst down) (fst (snd o)) ∙ pres1 (snd down))

    module By (v : Axis) (cov : Marked v) (z : fst K) (nz : Primitive z)
        (x : Input) (o : Origin v ∣ x ∣₂) (p : At.U.LeftNull x)
        (l : L.LeftNull) (q : L.RightNull) (e : L.value (l , q) ≡ z) where
      module B = At x
      module C = TodaFixedRight.Compare B.f d a b r v
      h = B.U.value (p , q)
      y = up h
      axis = π'∘∙Hom 22 v
      abstract
        compute : (u : fst V) (w : fst K) → fst axis w ≡ fst scale u →
          (fst pre u X.· fst axis z) ≡ fst δ y →
          fst δ (pos 32 ℤ[ Z ]· y) ≡ fst axis (adjust z w)
        compute u w t m = homPresℤ· δ y (pos 32) ∙ cong (fst scale) (sym m)
          ∙ pres· (snd scale) _ _
          ∙ cong₂ X._·_ (cong (fst scale) (triple u) ∙ powers V u 32 3
            ∙ cong (pos 3 ℤ[ V ]·_) (sym t) ∙ sym (homPresℤ· axis w (pos 3)))
            (sym (homPresℤ· axis z (pos 32)))
          ∙ sym (pres· (snd axis) _ _)

        witness : T.∥ Witness v ∥₁
        witness = T.rec T.squash₁ (λ { (u , m) → T.map
          (λ { (w , t) → B.first , y , adjust z w , prim z w nz ,
            compute u w t (cong (fst pre u X.·_) (sym (cong (fst axis) e))
              ∙ m ∙ cong (fst (π'∘∙Hom 22 r)) (sym (Iso.sec (fst (J.adj 22)) h))) ,
            snd (snd o) , B.send h T.∣ (p , q) , refl ∣₁ }) (cov u) })
          (C.send (fst o) p l q)

  abstract
    exists : Free 3 W → (v : Axis) → Marked v → T.∥ Witness v ∥₁
    exists old v cov = T.rec T.squash₁ (λ { (x , o) → see x o }) (obtain old v)
      where
      see : (x : fst U) → Origin v x → T.∥ Witness v ∥₁
      see = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) λ x o →
        T.rec2 T.squash₁ (λ { p (z , l , nz) → T.rec T.squash₁
          (λ { ((t , q) , e) → By.witness v cov z nz x o p t q e }) l })
          (pull v x o) basis

open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import StemSeven.TorsionTransfer using (Comm)
open import HigherStems.ScalarComposition using (degree)
open import HigherStems.SuspendedDegree using (ordinary-degree-class)
open import SuspendedClasses using (normalize)
open import SuspensionComposition using (iterate)
open import ThirdStageRaise using (step)
open import BetaOne using (α₁)
open import FourteenOctonionKernel using (E²)
open import SixthStageBottom using (Z)
open import SixthStageGenerator using (module R; Axis; G; Marked)
open import SixthRightRealization using (First; module Bracket)
open SixthRightWitness using (Witness; exists)
open import EighteenSeventhAxes using (axis)
open import EighteenSeventhImage using (previous)
import TodaNullFirst
import TodaPairRaise
import EighteenSeventhDescent as Descent

K = π'Gr 26 (S₊∙ 9)
raise = iterate 24 6 2

abstract
  marks : T.∥ Σ[ v ∈ Axis ] Marked v × Witness v ∥₁
  marks = T.rec T.squash₁ (λ { (v , t) → T.map (λ x → v , t , x) (exists previous v t) }) axis

  multiple : (f : First) → isInKer E² ∣ f ∣₂ →
    (x : fst G) → Bracket.Member f x →
    T.∥ Σ[ w ∈ fst K ] pos 3 ℤ[ K ]· w ≡ fst raise x ∥₁
  multiple f p x m = B.divides p _ (A.send
    (cong ∣_∣₂ (normalize 20 f)) (step 16) (ordinary-degree-class 23 3)
    (cong ∣_∣₂ (normalize 21 h)) (step 17) (ordinary-degree-class 24 3) x m)
    where
    h : S₊∙ 22 →∙ S₊∙ 8
    h = suspMap 20 f
    j : S₊∙ 23 →∙ S₊∙ 9
    j = suspMap 21 h
    module A = TodaPairRaise.Twice f (α₁ 16) (degree 23 3) h (α₁ 17) (degree 24 3)
      j (α₁ 18) (degree 25 3)
    module B = TodaNullFirst.Degree j (α₁ 18) 3

module To {U : Group₀} (c : Comm U) (r : GroupHom K U) where
  module A = Descent.To c (compGroupHom raise r)
  open A public using (module D; Test) renaming (First to Bottom)

  abstract
    divide : Bottom → Test
    divide first x = T.rec T.squash₁ (λ { (v , t , f , y , z , p , e , a , b) →
      A.detect first v t z p (pos 32 ℤ[ Z ]· y) e
        (T.map (λ { (w , q) → pos 32 ℤ[ U ]· fst r w , homPresℤ· D.P (fst r w) (pos 32)
          ∙ cong (pos 32 ℤ[ U ]·_) (sym (homPresℤ· r w (pos 3)) ∙ cong (fst r) q)
          ∙ sym (homPresℤ· A.f y (pos 32)) })
          (multiple f a (fst R.realize y) b)) x }) marks
