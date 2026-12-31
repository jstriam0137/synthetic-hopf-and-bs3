{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyRelativeBranches where

-- For a fixed realization, the chosen orientation and its translate
-- by κν² both lift to the corrected tower. Equality of their readings
-- would force equality of their values on γ.

open import Cubical.Foundations.Pointed
open import Cubical.Algebra.Group.Base using (GroupStr)

private module TwentyOtherOrientation where
  -- The two fourth roots remain possible even after fixing all three
  -- observations on D and the chosen half. Change the map by κν on the
  -- top cell. This changes its γ value by κν², since γ projects to ν.

  private module ThreeCellTranslation where
    -- Subtract a class on D. Every cohomological observation killed on
    -- the subtrahend is unchanged, and the change on γ is computed by
    -- projecting the subtrahend to the target.
    open import Cubical.Foundations.Prelude
    open import Cubical.Data.Nat using (ℕ)
    open import Cubical.Homotopy.Connected using (isConnected)
    open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
    open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
    open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHomRed; coHomFun∙; 0ₕ∙; _+ₕ∙_)
    open import ThreeCellNormalized using (D)
    import ThreeCellDifference

    module At {X Y : Pointed₀} (c : isConnected 40 (typ X)) (d : isConnected 40 (typ Y))
      (p : X →∙ Y) (b w : D →∙ X) where
      private
        module A (n : ℕ) = AbGroupStr (snd (coHomRedGr n ℤ/2 D))
        module K = GroupStr (snd (π'Gr 65 Y))
        module M = ThreeCellDifference.At X c b w
        module Q = ThreeCellDifference.At Y d (p ∘∙ b) (p ∘∙ w)
      open M public using (Difference; exists)

      module For (h : D →∙ X) (q : Difference h) where
        private
          module E = M.Effect h q
          module F = Q.Effect (p ∘∙ h) (E.post d p)
        abstract
          same : (n : ℕ) (u : coHomRed n ℤ/2 X) → coHomFun∙ n w u ≡ 0ₕ∙ n →
            coHomFun∙ n h u ≡ coHomFun∙ n b u
          same n u a = E.pull n u ∙ cong (coHomFun∙ n b u +ₕ∙_) a ∙ A.+IdR n _

          evaluate : (γ : π' 66 D) → fst (π'∘∙Hom 65 (p ∘∙ h)) γ ≡
            fst (π'∘∙Hom 65 (p ∘∙ b)) γ K.· K.inv (fst (π'∘∙Hom 65 (p ∘∙ w)) γ)
          evaluate = F.after

  open import Cubical.Foundations.Prelude hiding (lift)
  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import Cubical.Data.Bool.Base using (false)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  import Cubical.HITs.SetTruncation as ST
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  open import Cubical.Homotopy.Group.Base using (π'; π'-comm; π'∘∙Hom)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
  open import StableTower using (T₁₂; x₃)
  open import HopfWitnesses using (ν₆₀)
  open import KappaNuSphere using (κν)
  open import KappaNuSquare using (X; by-nu; κν²; period; nonzero)
  open import TwentyChosenGamma using (D; γ; bottom; represents; module Model)
  import TwentyMarkedGamma
  import TwentyRelativeInputs

  import FourteenDepth
  import KappaNuStable
  import KappaNuAxis
  import StableTimeline
  import DyadicPowers
  open ST using (∣_∣₂)
  open IsGroupHom

  private
    module G = GroupStr (snd X)
    module B = GroupTheory X
    module M = DyadicPowers.At (Group→AbGroup X (π'-comm 64 {A = S₊∙ 46}))
    twice = M.D 1
    abstract
      fixed : (x : fst X) → twice (κν² G.· x) ≡ twice x
      fixed x = pres· (snd (M.mul 1)) κν² x ∙ cong (G._· twice x) period ∙ G.·IdL _

      moves : (x : fst X) → ¬ (κν² G.· x ≡ x)
      moves x p = nonzero (B.·CancelR x (p ∙ sym (G.·IdL x)))

      translate : (x : fst X) → x G.· G.inv κν² ≡ κν² G.· x
      translate x = cong (x G.·_) (sym (B.invUniqueR {g = κν²} {h = κν²} period))
        ∙ π'-comm 64 {A = S₊∙ 46} x κν²

  module Over (t : T₁₂) where
    open StableTimeline.Over t using (o₃; X₃; X₄; t₃; module B₀; module B₁; module B₂; module B₃)
    open TwentyMarkedGamma.Over t using (value; down; Oriented; Mark)
    open TwentyRelativeInputs.Over t false using (Good)

    private
      module K = KappaNuAxis.Over t
      p₀ = B₀.S.projection
      p₁ = B₁.S.projection
      p₂ = B₂.S.projection
      p₃ = B₃.S.projection

      c₃ : isConnected 44 (typ X₃)
      c₃ = fst (fst (snd (snd (x₃ t₃))))

      Witness = Σ[ v ∈ (S₊∙ 63 →∙ X₄) ] ∣ down ∘∙ (p₃ ∘∙ v) ∣₂ ≡ κν

      abstract
        project : (v : S₊∙ 63 →∙ X₄) → ∣ down ∘∙ (p₃ ∘∙ v) ∣₂ ≡ fst K.f₄ ∣ v ∣₂
        project v = cong ∣_∣₂ (∘∙-assoc p₀ (p₁ ∘∙ p₂) (p₃ ∘∙ v)
          ∙ cong (p₀ ∘∙_) (∘∙-assoc p₁ p₂ (p₃ ∘∙ v)))

        lift : T.∥ Witness ∥₁
        lift = T.map (λ { (v , nz) → (v ∘∙ ν₆₀) ,
          project (v ∘∙ ν₆₀) ∙ KappaNuStable.Over.read-nu t v (K.survives v nz) })
          (FourteenDepth.Over.hit t KappaNuStable.odd)

      module Axis (v : S₊∙ 63 →∙ X₄) (p : ∣ down ∘∙ (p₃ ∘∙ v) ∣₂ ≡ κν) where
        y = v ∘∙ Model.projection
        w = p₃ ∘∙ y

        abstract
          image : value w ≡ κν²
          image = T.rec (ST.squash₂ _ _) (λ { (q , e) →
            cong (fst (π'∘∙Hom 65 (down ∘∙ w))) (sym e)
            ∙ cong ∣_∣₂ (cong (_∘∙ Model.coextension q)
              (cong (down ∘∙_) (sym (∘∙-assoc p₃ v Model.projection))
                ∙ sym (∘∙-assoc down (p₃ ∘∙ v) Model.projection))
              ∙ ∘∙-assoc (down ∘∙ (p₃ ∘∙ v)) Model.projection (Model.coextension q)
              ∙ cong ((down ∘∙ (p₃ ∘∙ v)) ∘∙_) (Model.E.lift q))
            ∙ cong (fst by-nu) p }) represents

          five : ∣ o₃ (5 , tt) ∘∙ w ∣₂ ≡ 0ₕ∙ 60
          five = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 60)
            (funExt λ a i → snd (fst y a) i (5 , tt)))

          six : ∣ o₃ (6 , tt) ∘∙ w ∣₂ ≡ 0ₕ∙ 61
          six = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 61)
            (funExt λ a i → snd (fst y a) i (6 , tt)))

          seven : ∣ o₃ (7 , tt) ∘∙ w ∣₂ ≡ 0ₕ∙ 63
          seven = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM 63)
            (funExt λ a i → snd (fst y a) i (7 , tt)))

    Mirror : (b b′ : Oriented) → Type₀
    Mirror b b′ = Good b′ × (value (fst b′) ≡ κν² G.· value (fst b)) × (¬ (value (fst b′) ≡ value (fst b)))

    private
      module With (b : Oriented) (u : Good b) (z : Witness) where
        a = fst b
        open Axis (fst z) (snd z) using (w; image; five; six; seven)
        module Change = ThreeCellTranslation.At (isConnectedSubtr 40 4 c₃)
          (isConnectedSubtr 40 7 (sphereConnected 46)) down a w

        module New (h : D →∙ X₃) (r : Change.Difference h) where
          module E = Change.For h r
          q = o₃ (5 , tt)

          abstract
            shift : value h ≡ κν² G.· value a
            shift = E.evaluate γ ∙ cong (value a G.·_) (cong G.inv image) ∙ translate (value a)

            restrict : ∣ q ∘∙ (a ∘∙ bottom) ∣₂ ≡ ∣ q ∘∙ (h ∘∙ bottom) ∣₂
            restrict = cong ∣_∣₂ (sym (∘∙-assoc q a bottom))
              ∙ cong (ST.map (_∘∙ bottom)) (sym (E.same 60 ∣ q ∣₂ five))
              ∙ cong ∣_∣₂ (∘∙-assoc q h bottom)

            mark : Mark h
            mark = (λ e → fst (fst (snd b)) (restrict ∙ e)) ,
              E.same 63 ∣ o₃ (7 , tt) ∣₂ seven ∙ snd (fst (snd b))

          next : Oriented
          next = h , mark , (cong twice shift ∙ fixed (value a) ∙ snd (snd b))

          mirror : Mirror b next
          mirror = (E.same 61 ∣ o₃ (6 , tt) ∣₂ six ∙ u) , shift ,
            λ e → moves (value a) (sym shift ∙ e)

        obtain : T.∥ Σ[ b′ ∈ Oriented ] Mirror b b′ ∥₁
        obtain = T.map (λ { (h , r) → New.next h r , New.mirror h r }) Change.exists

    abstract
      other : (b : Oriented) → Good b → T.∥ Σ[ b′ ∈ Oriented ] Mirror b b′ ∥₁
      other b u = T.rec T.squash₁ (With.obtain b u) lift

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (false)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
open import HopfInvariantOne.Geometry.FiniteEMLifting using (module Coordinates)
open import SeparatedCells using (H)
open import StableTower using (T₁₂)
open import KappaNuSquare using (X; κν²; period)
open import ThreeCellNormalized using (D)
open import TwentyRelativeStage using (module M)
import TwentyRelativeStart
import TwentyRelativePair

import TwentyRelativeOperation
import TwentyRelativeTransfer
import TwentyRelativeSeparation
import StableTimeline

private
  module G = GroupStr (snd X)
  module B = GroupTheory X
  abstract
    undo : (x y : fst X) → y ≡ κν² G.· x → x G.· G.inv y ≡ κν²
    undo x y e = B.·CancelR y (sym (G.·Assoc _ _ _)
      ∙ cong (x G.·_) (G.·InvL y) ∙ G.·IdR _
      ∙ sym (G.·IdL x) ∙ cong (G._· x) (sym period) ∙ sym (G.·Assoc _ _ _)
      ∙ cong (κν² G.·_) (sym e))

module Over (t : T₁₂) where
  open StableTimeline.Over t using (o₃; X₃)
  open TwentyRelativeStart.Over t public using
    (ready; presented; Oriented; value; Good; Realization; Start; Fold; module For; module One; module C)
  private
    module Pair = TwentyRelativePair.Over t false
    module Other = TwentyOtherOrientation.Over t

  module At (v : Realization) where
    module A = TwentyRelativeOperation.Over false X₃ o₃ ready presented v
    module S = A.S
    step = S.projection
    Map = D →∙ S.next
    Display : Oriented → Map → Type₀
    Display b x = For.Projection b (step ∘∙ x) × Fold (step ∘∙ x)
    Branch = Σ[ b ∈ Oriented ] Good b × (Σ[ x ∈ Map ] Display b x)

    tag : Branch → fst X
    tag z = value (fst (fst z))

    map : Branch → Map
    map z = fst (snd (snd z))

    read : A.Observation → Branch → H 63 D
    read e z = coHomFun∙ 63 (map z) (fst e)

    private
      module Transfer = TwentyRelativeTransfer.Over.At t false v
      module Separate = TwentyRelativeSeparation.Over.At t false v
      module Initial (b : Oriented) (u : Good b) (a : D →∙ C.next)
        (p : For.Projection b a) (f : Fold a) where
        module Prism = Coordinates {L = M.coordinates} (λ i → fst (v i)) a

        result : Prism.LiftData → Branch
        result (x , q) = b , u , x , (cong (C.projection ∘∙_) q ∙ p) , subst Fold (sym q) f

      module Two (b b′ : Oriented) (u : Good b) (u′ : Good b′) where
        module P = Pair.For b b′ u u′
        module W = P.Witness

        module With (x : Map) (p : Display b x) where
          private
            a = step ∘∙ x
          module Shift (r : value (fst b′) ≡ κν² G.· value (fst b)) where
            module Given (z : P.Witness) (i : W.first z ≡ a) where
              private
                high : P.image z ≡ κν²
                high = W.evaluate z ∙ undo _ _ r

              abstract
                aligned : T.∥ Σ[ x′ ∈ Map ] Display b′ x′ ∥₁
                aligned = T.map (λ { (x′ , left , right) →
                  x′ , (left ∙ W.q z) , (right ∙ W.fold′ z) })
                  (Transfer.align x (W.first z) (W.second z) (W.δ z) (cong ∣_∣₂ (sym i))
                    (W.diff z) (W.y z) (W.lifted z) (W.bottom-zero z) high)

            abstract
              obtain : T.∥ Σ[ x′ ∈ Map ] Display b′ x′ ∥₁
              obtain = T.rec T.squash₁ (λ { (w , q , g) →
                T.rec T.squash₁ (λ { (z , i , _) → Given.aligned z i })
                  (P.compare a w (fst p) q (snd p) g) }) (One.exists b′ u′)

          module Compare (e : A.Observation) (x′ : Map) (q : Display b′ x′)
              (r : coHomFun∙ 63 x (fst e) ≡ coHomFun∙ 63 x′ (fst e)) where
            private module E = Separate.Read e x x′ r
            abstract
              equal : value (fst b) ≡ value (fst b′)
              equal = T.rec (G.is-set _ _) (λ { (z , i , j) → P.equal z
                (E.separate (W.first z) (W.second z) (W.δ z) (cong ∣_∣₂ (sym i)) (cong ∣_∣₂ (sym j))
                  (W.diff z) (W.y z) (W.lifted z) (W.bottom-zero z)) })
                (P.compare a (step ∘∙ x′) (fst p) (fst q) (snd p) (snd q))

    abstract
      begin : Start v → T.∥ Branch ∥₁
      begin (b , u , a , p , f , n) = T.map (Initial.result b u a p f) (Initial.Prism.merely-lift b u a p f n)

      other : (z : Branch) → T.∥ Σ[ w ∈ Branch ] ¬ (tag w ≡ tag z) ∥₁
      other (b , u , x , p) = T.rec T.squash₁ (λ { (b′ , u′ , r , n) →
        T.map (λ y → (b′ , u′ , y) , n) (Two.With.Shift.obtain b b′ u u′ x p r) })
        (Other.other b u)

      equal : (e : A.Observation) (z w : Branch) → read e z ≡ read e w → tag z ≡ tag w
      equal e (b , u , x , p) (b′ , u′ , x′ , q) r = Two.With.Compare.equal b b′ u u′ x p e x′ q r
