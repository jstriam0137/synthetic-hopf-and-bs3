{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenThreeLow where

-- A nonzero element of order three in π₁₄(S³). A coextension of the
-- third-primary class in stem seven through the degree-three pair
-- is detected by its top projection after five suspensions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (rUnit; rCancel; lUnit; lCancel; assoc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Susp using (north; south; merid; suspFun∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; botᵣ)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import StableStems.Range using (module Stem)
open import StemSeven.ProjectiveExtension using (L; module Sphere)
open import StemSeven.SphereCoextension using (module Over)
open import StemSeven.CircleExponents using (seven)
open import StemSeven.FourthStem using (eta-onto)
open import StemSeven.TripleSix using (twelve)
open import StemSeven.PrimaryAssembly using (α₃; α₃-period; α₃-nonzero)
open import StemSeven.FromThree using (S)
open import StemSeven.SixKernel using (E)
open import StemSeven.TorsionTransfer using (inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import UnstableClient using (six-injective)
open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
open import HigherStems.SuspendedDegree using (ordinary-source-degree)
open import TripleConeTest using (d; C; q)
open import CellObstruction using (Null; free)
import CellPowers
import LiteralRise
import CircleLongMap
import TripleConeTest

G = π'Gr 13 (S₊∙ 3)

private
  module A = LiteralRise.From 9 (S₊∙ 3)
  module B = LiteralRise.From 12 (S₊∙ 6)
  V = π'Gr 11 (S₊∙ 5)
  W = π'Gr 12 (S₊∙ 6)
  h = fst (A.rise 2) α₃
  top = fst (A.rise 3) α₃
  module M = GroupStr (snd G)
  open IsGroupHom

  abstract
    liftable : fst (π'∘∙Hom 11 d) h ≡ 1π' 12
    liftable = ST.elim {B = λ x → fst (π'∘∙Hom 11 d) (fst step x) ≡ pos 3 ℤ[ V ]· fst step x}
      (λ _ → ST.isSetPathImplicit) (λ f → target-degree f 3) (fst (A.rise 1) α₃)
      ∙ sym (homPresℤ· (A.rise 2) α₃ (pos 3)) ∙ cong (fst (A.rise 2)) α₃-period
      ∙ pres1 (snd (A.rise 2))
      where
      step : Cubical.Algebra.Group.Morphisms.GroupHom (π'Gr 10 (S₊∙ 4)) V
      step = suspMapπ'Hom {A = S₊∙ 4} 10

    coextend : T.∥ Σ[ y ∈ (S₊∙ 13 →∙ C) ] ∣ q ∘∙ y ∣₂ ≡ top ∥₁
    coextend = Over.extend {m = 11} d h liftable

    live : ¬ (fst (B.rise 5) top ≡ 1π' 18)
    live e = α₃-nonzero (six-injective _ (sym (retEq u (fst E α₃))
      ∙ cong (invEq u) (e ∙ sym (pres1 (snd (Stem.stabilize 7 2)))) ∙ retEq u _))
      where
      u : fst (Stem.G 7 0) Cubical.Foundations.Equiv.≃ fst (Stem.G 7 2)
      u = fst (Stem.stabilize 7 2)

    eight : ¬ (fst (B.rise 5) (pos 8 ℤ[ W ]· top) ≡ 1π' 18)
    eight e = live (sym (snd (inverse 3 8 2 5 refl) (Stem.G 7 2) _ period)
      ∙ cong (pos 2 ℤ[ Stem.G 7 2 ]·_) (sym (homPresℤ· (B.rise 5) top (pos 8)) ∙ e)
      ∙ rUnitℤ· (Stem.G 7 2) (pos 2))
      where
      period : pos 3 ℤ[ Stem.G 7 2 ]· fst (B.rise 5) top ≡ 1π' 18
      period = sym (homPresℤ· (A.rise 8) α₃ (pos 3)) ∙ cong (fst (A.rise 8)) α₃-period
        ∙ pres1 (snd (A.rise 8))

    period : CellPowers.Period 24 (typ C)
    period = CellPowers.step 4 12 2 (fst d) (CellPowers.sphere 4 12 twelve) (seven eta-onto)

    reflect : (v : S₊ 13 → L) → Sphere.Null 12 v 8 → Null (v ∘ fst (degree 12 8))
    reflect v e = T.map (λ { (w , p) → v north , funExt λ x →
      rUnit _ ∙ cong (v (fst (degree 12 8) x) ∙_) (sym (lCancel (v north)))
        ∙ assoc _ _ _ ∙ cong (_∙ v north)
           (subst (λ u → cong u (merid x) ≡ cong u (merid (ptSn 13))) (sym p) refl
             ∙ rCancel (v north)) ∙ sym (lUnit _) })
      (free (r ∘∙ suspFun∙ (fst (degree 12 8))) (ordinary-source-degree 12 8 r ∙ e))
      where
      r : S₊∙ 14 →∙ S₊∙ 3
      r = botᵣ {A = S₊∙ 2} 13 ((λ x → v x ∙ sym (v north)) , rCancel _)

Result = T.∥ Σ[ x ∈ fst G ] ((pos 3 ℤ[ G ]· x ≡ 1π' 14) × (¬ (x ≡ 1π' 14))) ∥₁

abstract
  order-three : Result
  order-three = T.rec2 T.squash₁ (λ { (w , detects) (y , eq) →
    T.map (λ { (r , factor) →
      let v = r ∘ fst y
          x = Sphere.value 12 v
      in pos 8 ℤ[ G ]· x ,
         sym (multiply G x 3 8) ∙ T.rec (M.is-set _ _) (λ s → Sphere.from-null 12 v 24 (s ∘ fst y)) (period r) ,
         λ z → eight (cong (fst (B.rise 5))
           (cong (pos 8 ℤ[ W ]·_) (sym eq) ∙ sym (source-degree 12 8 (q ∘∙ y))
             ∙ cong ∣_∣₂ (∘∙-assoc q y (degree 12 8)))
           ∙ sym (B.compare 5 (q ∘∙ (y ∘∙ degree 12 8)))
           ∙ detects (y ∘∙ degree 12 8) (factor (y ∘∙ degree 12 8) (reflect v z))) })
      (CircleLongMap.factor w) }) TripleConeTest.exists coextend
