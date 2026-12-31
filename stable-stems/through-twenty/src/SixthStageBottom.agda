{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixthStageBottom where

-- The projected S¹¹ rim kills the Hopf component. Thus every
-- fourth multiple of a bottom-sphere value in π₂₄(J₂(S⁶))
-- is already obtained by suspending from S⁵.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import SixthRimProjection using (module L; module D; module M; module Column; one)
import SixthRimProjection as Rim
open IsGroupHom

module Q = Column 22
Z = π'Gr 23 M.stage
X = π'Gr 22 (S₊∙ 5)
E = suspMapπ'Hom {A = S₊∙ 5} 22
i = compGroupHom E Q.j
Cover = (x : fst Q.B) → isInIm Q.E (pos 2 ℤ[ Q.B ]· x)
Span = (v : fst Q.A) → isInIm i (pos 4 ℤ[ Z ]· fst Q.j v)

module At (c : isContr (π' 12 (S₊∙ 7))) (cover : Cover)
  (h : L.James) (hit : isInIm (L.H h 9) (pos 2 ℤ[ D.B ]· one))
  (exact : (x : fst Q.A) → isInKer (L.H h 22) x → isInIm E x) where
  private
    module R = Rim.On h c hit 22
    H = L.H h 22
    module G = GroupStr (snd Q.A)
    module U = GroupStr (snd Q.B)
    module B = GroupStr (snd Z)
    abstract
      adjust : (v : fst Q.A) (u : fst Q.B) → fst H (fst Q.w u) ≡ pos 4 ℤ[ Q.B ]· fst H v →
        isInIm i (pos 4 ℤ[ Z ]· fst Q.j v)
      adjust v u p = T.map (λ { (a , s) → a , cong (fst Q.j) s
        ∙ pres· (snd Q.j) _ _ ∙ cong₂ B._·_ (homPresℤ· Q.j v (pos 4))
          (presinv (snd Q.j) _ ∙ cong B.inv (Q.vanishes u) ∙ GroupTheory.inv1g Z) ∙ B.·IdR _ })
        (exact ((pos 4 ℤ[ Q.A ]· v) G.· G.inv (fst Q.w u))
          (pres· (snd H) _ _ ∙ cong₂ U._·_ (homPresℤ· H v (pos 4))
            (presinv (snd H) _ ∙ cong U.inv p) ∙ U.·InvR _))

  abstract
    bottom : Span
    bottom v = T.rec T.squash₁ (λ { (u , t) → adjust v u (t ∙ sym (multiply Q.B (fst H v) 2 2)) })
      (R.image (pos 2 ℤ[ Q.B ]· fst H v) (cover (fst H v)))
