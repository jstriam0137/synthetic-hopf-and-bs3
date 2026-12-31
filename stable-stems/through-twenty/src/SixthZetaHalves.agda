{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthZetaHalves where

-- The indeterminacy on the left vanishes because every 11-class
-- on S⁶ is a multiple of the Whitehead square. No condition on the
-- right entry other than bracket membership is needed.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.Susp.Base using (suspFun∙)
open import Cubical.Data.Int.Base using (pos)

private module TodaDegreeTransfer where
  -- Compare the two ways of moving a scalar from the left entry
  -- of a bracket past a suspended factor. The inner nullhomotopy
  -- is shared, so the only error term is a right multiple of Eh.
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import HopfLiftDesuspension using (suspend-composite-at)
  open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
  open import HigherStems.SuspendedDegree using (suspended-degree-class)
  import HigherStems.Toda as Toda
  import HigherStems.TodaNaturality as Natural
  import HigherStems.TodaNullVariation as V

  module At {n m l r : ℕ} (a : S₊∙ (suc m) →∙ S₊∙ (suc n))
    (g : S₊∙ (suc l) →∙ S₊∙ (suc (suc m)))
    (h : S₊∙ (suc r) →∙ S₊∙ (suc l)) (k : ℕ) where
    f = suspMap m a
    d = degree (suc m) k
    e = degree (suc n) k
    Y = S₊∙ (suc (suc n))
    G = π'Gr (suc r) Y
    E = suspMapπ'Hom {A = Y} (suc r)
    R = π'Gr (suc (suc r)) (S₊∙ (suc (suc (suc n))))
    module Start = Toda.Bracket d g h using (Classes; LeftNull; Member; RightNull; value)
    module End = Toda.Bracket f g h using (LeftNull; value)
    module A = Natural.Post f d g h using (class-map; left-null; value-natural)
    module B = Natural.Post e f g h using (class-map; left-null; value-natural)
    module Compare = V.For (e ∘∙ f) g h using (left-difference; left-variation)

    abstract
      slides : ∣ f ∘∙ d ∣₂ ≡ ∣ e ∘∙ f ∣₂
      slides = source-degree (suc m) k f ∙ sym (target-degree a k)

      on-suspension : (x : fst G) → fst E (B.class-map x) ≡ pos k ℤ[ R ]· fst E x
      on-suspension = S.elim (λ _ → S.isSetPathImplicit) λ u →
        cong ∣_∣₂ (suspend-composite-at (suc n) (suc r) e u)
        ∙ cong (S.map (_∘∙ suspMap (suc r) u)) (suspended-degree-class (suc n) k)
        ∙ target-degree u k

    module Along (vanishes : (u : S₊∙ (suc (suc l)) →∙ Y) →
        ∣ u ∘∙ suspFun∙ (fst h) ∣₂ ≡ 1π' (suc (suc r))) where
      private
        module With (t : f ∘∙ d ≡ e ∘∙ f) where
          module C = V.ReplaceLeft g h t using (left-null; representative-natural)
          abstract
            compare : (p : Start.LeftNull) (q : Start.RightNull) (b : End.LeftNull) →
              A.class-map (Start.value (p , q)) ≡ B.class-map (End.value (b , q))
            compare p q b = A.value-natural (p , q)
              ∙ cong ∣_∣₂ (C.representative-natural (A.left-null p) q)
              ∙ Compare.left-variation (C.left-null (A.left-null p)) (B.left-null b) q
                  (vanishes (Compare.left-difference (C.left-null (A.left-null p)) (B.left-null b)))
              ∙ sym (B.value-natural (b , q))

      abstract
        transfer : (z : Start.Classes) → Start.Member z →
          ∣ f ∘∙ g ∣₂ ≡ 1π' (suc l) →
          T.∥ Σ[ x ∈ fst G ] fst E (A.class-map z) ≡ pos k ℤ[ R ]· fst E x ∥₁
        transfer z p q = T.rec2 T.squash₁ (λ { ((a , r) , u) b → T.map
          (λ t → End.value (b , r) , cong (fst E)
            (cong A.class-map (sym u) ∙ With.compare t a r b) ∙ on-suspension (End.value (b , r)))
          (Iso.fun S.PathIdTrunc₀Iso slides) }) p (Iso.fun S.PathIdTrunc₀Iso q)

open import Cubical.Foundations.Isomorphism using (Iso)
import Cubical.HITs.SetTruncation as S
import Cubical.Data.Empty as Empty
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import LowProducts using (ν; η; module StableRight)
open import HigherStems.ScalarComposition using (degree)
open import FourteenthSixDescent using (A₆; A₇; E₆)
open import SixthSuspensionKernel using (module W)
import WhiteheadPostNine as Whitehead

import HigherStems.Toda as Toda
open IsGroupHom
open S using (∣_∣₂)

Y = π'Gr 19 (S₊∙ 9)
post = π'∘∙Hom 19 (ν 1)

private
  abstract
    zero : (u : S₊∙ 11 →∙ S₊∙ 6) (g : S₊∙ 20 →∙ S₊∙ 11) → ∣ u ∘∙ g ∣₂ ≡ 1π' 20
    zero u g = T.rec (S.squash₂ _ _) (λ { (n , t) →
      sym (cong (fst pre) t) ∙ homPresℤ· pre W.square n
        ∙ cong (n ℤ[ A₆ ]·_) (Whitehead.vanishes ∣ g ∣₂) ∙ rUnitℤ· A₆ n })
      (W.kernel→multiple ∣ u ∣₂ (isContr→isProp (fifth-stem 0) _ _))
      where
      pre : Cubical.Algebra.Group.Morphisms.GroupHom W.G A₆
      pre = StableRight.precompose 9 0 g (S₊∙ 6)

module With (h : S₊∙ 19 →∙ S₊∙ 10) where
  module B = Toda.Bracket (degree 8 2) (η 6) h
  private
    module J = TodaDegreeTransfer.At (ν 0) (η 6) h 2 using (module Along)
    module V = J.Along (λ u → zero u (suspFun∙ (fst h))) using (transfer)

  abstract
    halves : (z : fst Y) → B.Member z →
      T.∥ Σ[ x ∈ fst A₆ ] fst E₆ (fst post z) ≡ pos 2 ℤ[ A₇ ]· fst E₆ x ∥₁
    halves z b = V.transfer z b (isContr→isProp (fourth-stem 0) _ _)
