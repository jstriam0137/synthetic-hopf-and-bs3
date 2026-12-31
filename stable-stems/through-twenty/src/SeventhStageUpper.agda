{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SeventhStageUpper where

-- The boundary of a class at the two-letter stage on S⁶ has
-- order dividing 896. This leaves only the first stage at three.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (Group₀)
open import StemSeven.TorsionTransfer using (Comm)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import RelativeMultiple using (Killed)
open import SixthRimProjection using (module L; module D; module M; module Column; one)
open import SixthRimNext using (twenty-two; V)
import SixthRimProjection as Rim
import ScalarDivision
open import StemSeven.TorsionTransfer using (inverse)
open import RelativeMultiple using (Divisible)
open import GeneratedFrames using (Generated)
open import PrimaryVanishing using (Free)
import UnstableInduction
import FiniteImageCancellation
open IsGroupHom

module P = Column 20
module Q = Column 21
X = π'Gr 21 (S₊∙ 5)
Z = π'Gr 22 M.stage
E = suspMapπ'Hom {A = S₊∙ 5} 21
d = M.Q.B→fib 21

module At (zero : isContr (π' 12 (S₊∙ 7)))
    (ten : Killed 2 (π'Gr 9 (S₊∙ 5))) (thirteen : Killed 2 (π'Gr 12 (S₊∙ 7)))
    (six : Killed 2 (π'Gr 22 (S₊∙ 17))) (last : Killed 2 Q.B)
    (cover : (y : fst P.B) → isInIm P.E (pos 56 ℤ[ P.B ]· y))
    (h : L.James) (hit : isInIm (L.H h 9) (pos 2 ℤ[ D.B ]· one))
    (exact : (x : fst Q.A) → isInKer (L.H h 21) x → isInIm E x) where
  private
    module A = Rim.On h zero hit 20
    abstract
      kernel : (v : fst P.B) → isInKer P.w v → Period 112 P.B v
      kernel v t = multiply P.B v 2 56 ∙ A.kernel _ (cover v)
        (homPresℤ· A.p₂ v (pos 56) ∙ cong (pos 56 ℤ[ P.B ]·_)
          (cong (fst (L.H h 20)) t ∙ pres1 (snd (L.H h 20))) ∙ rUnitℤ· P.B (pos 56))

      boundary : (x : fst Z) → Period 896 V (fst d x)
      boundary x = multiply V _ 112 8 ∙ T.rec (S.squash₂ _ _) (λ { (v , t) →
        cong (pos 112 ℤ[ V ]·_) (sym t) ∙ send {n = 112} P.r v (kernel v
          (cong (fst P.p) t ∙ homPresℤ· P.p (fst d x) (pos 8)
            ∙ cong (pos 8 ℤ[ P.A ]·_) (M.Q.Im-B→fib⊂Ker-fib→A 21 (fst d x) T.∣ x , refl ∣₁)
            ∙ rUnitℤ· P.A (pos 8))) }) (twenty-two six thirteen ten (fst d x))

  inclusion = compGroupHom E Q.j
  private module First = UnstableInduction.At 3

  abstract
    lift-multiple : (x : fst Z) → isInIm inclusion (pos 1792 ℤ[ Z ]· x)
    lift-multiple x = T.rec T.squash₁ (λ { (v , t) → T.map
      (λ { (y , q) → y , cong (fst Q.j) q ∙ homPresℤ· Q.j v (pos 2)
        ∙ cong (pos 2 ℤ[ Z ]·_) t ∙ sym (multiply Z x 2 896) })
      (exact _ (homPresℤ· (L.H h 21) v (pos 2) ∙ last _)) })
      (M.Q.Ker-B→fib⊂Im-A→B 21 _ (homPresℤ· d x (pos 896) ∙ boundary x))

    free : Generated (First.G 17) → Divisible 3 X → Free 3 Z
    free gen div = FiniteImageCancellation.At.multiple 3 (First.G 17) inclusion gen div
      1792 (inverse 3 1792 1 597 refl) lift-multiple

  module To {G : Group₀} (c : Comm G) (r : GroupHom Z G) where
    module S₀ = ScalarDivision.At G c 3
    private
      u = compGroupHom Q.j r
    abstract
      middle : ((x : fst X) → S₀.Has (fst u (fst E x))) →
        (v : fst Q.A) → S₀.Has (fst u v)
      middle b = S₀.through E (L.H h 21) exact 2 2 1 refl last u b

      stage : ((x : fst X) → S₀.Has (fst u (fst E x))) →
        (v : fst Z) → S₀.Has (fst r v)
      stage b x = S₀.drop 896 2 597 refl (fst r x) (T.rec T.squash₁
        (λ { (v , t) → subst S₀.Has (cong (fst r) t ∙ homPresℤ· r x (pos 896)) (middle b v) })
        (M.Q.Ker-B→fib⊂Im-A→B 21 _ (homPresℤ· d x (pos 896) ∙ boundary x)))
