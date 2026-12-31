{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeR43Calibrated where

-- Mark all solutions of the original row on W, using the two
-- primary equalities only. In particular no representative of
-- the final nullhomotopy is required.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as T

private module EMTrackFactorization where
  -- If each factorization through a fixed midpoint has the same
  -- measurement for a fixed last track, a mark on that last part
  -- determines a mark on the whole path.
  open import Cubical.Data.Bool using (false)
  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.Algebra.AbGroup.Base
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
  open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
  open import PointwiseAdem using (E; add)
  open import EMTrackTest using (module At; module F)
  open import AdamsTerms using (H)
  import BinaryTrackMark as Bits
  open IsGroupHom
  import EMTrackMark as Marks

  module On (k : ℕ) (X : Pointed₀) (ψ : AbGroupHom (H X (suc k)) Scalars) where
    module A = At k
    module S = A.On X ψ
    module R = Marks.Over.AtTest k X ψ
    open Marks.Over k X using (U)
    open A.D.On X using (Track)
    open S using (read; compose)
    module Via {a b c : U} {I : Type} (options : T.∥ I ∥₁)
        (route : I → Track b c → Track a c)
        (first : (p : Track b c) (i j : I) → read (route i p) (route j p) ≡ false)
        (second : (i : I) (p q : Track b c) → read (route i p) (route i q) ≡ read p q) where
      private
        trivial : Bits.Mark {I} (λ _ _ → false)
        trivial = (λ _ → false) , options , λ _ _ → sym (F.+IdR false)
      abstract
        transfer : R.Mark b c → R.Mark a c
        transfer m = R.Pair.both a c {I = I} {J = Track b c}
          {s = λ _ _ → false} {v = read {b} {c}} trivial m route λ i j p q →
            compose (route i p) (route j p) (route j q) ∙ cong₂ F._+_ (first p i j) (second j p q)

private module ProbeR43Exact where
  -- A solution of the low and high equations determines representatives
  -- of both primary classes. The resulting endpoint is either constant
  -- or the same secondary map, independent of the solution.

  open import Cubical.Data.Sigma using (_×_)

  private module Folded where
    -- Representatives for the folded equation. The only secondary term
    -- on the product is the fixed defect, switched by a single bit.

    open import Cubical.Data.Bool using (Bool; false)
    open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
    open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
    open import FibreBinaryBoundary using (scale)
    open import AdamsTerms using (H)
    open import R43SecondarySquare using (row)

    private module R43FoldedPaths where
      -- Pass from the two input classes to the folded nullhomotopy problem
      -- on a pullback. Changing either of the paths to representatives has
      -- zero measured effect.
      open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ∙_)
      open import PointwiseAdem using (E; add)
      open import ProbeRotationColumns using (M)
      open import ProbeCharacter using (χ)
      import R43Fold as F
      import R43FoldClasses as C
      import R43FreeLoop

      module On {W X : Pointed₀} (π : W →∙ X)
          (t : typ W → E 53) (s : typ W → E 54) (d : typ X → E 60)
          (formula : (w : typ W) → row (t w) (s w) ≡ d (fst π w)) where
        module A = C.On W
        module B = A.Along π t s
        module D = C.On X
        module For (x : typ X → E 53) (y : typ X → E 54) (i j : Bool) where
          u : typ W → E 53
          u w = F.left (x (fst π w)) (t w) i
          v : typ W → E 54
          v w = F.right (y (fst π w)) (t w) (s w) i j
          reduced : typ X → E 60
          reduced z = add 60 (row (x z) (y z)) (F.scale 60 (d z) i)
          Last = (w : typ W) → reduced (fst π w) ≡ 0ₖ 60
          abstract
            step : (w : typ W) → row (u w) (v w) ≡ reduced (fst π w)
            step w = F.formula (x (fst π w)) (y (fst π w)) (t w) (s w) _ (formula w) i j

          module From (a : typ W → E 53) (b : typ W → E 54) where
            Paths = (a ≡ u) × (b ≡ v)
            End = (w : typ W) → row (a w) (b w) ≡ 0ₖ 60

            abstract
              paths : A.In.class 52 u ≡ A.In.class 52 a → A.In.class 53 v ≡ A.In.class 53 b →
                T.∥ Paths ∥₁
              paths h e = T.map2 _,_ (A.In.compare 52 a u (sym h)) (A.In.compare 53 b v (sym e))

            initial : Paths → (w : typ W) → row (a w) (b w) ≡ row (u w) (v w)
            initial p w l = row (fst p l w) (snd p l w)
            route : Paths → Last → End
            route p h w = initial p w ∙ step w ∙ h w

            backward : Paths → End → Last
            backward p h w = sym (step w) ∙ sym (initial p w) ∙ h w

            module Test (ψ : χ W)
                (kills : (x : fst (H W 52)) (y : fst (H W 53)) →
                  fst ψ (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 52 1 x)) +ₕ∙
                    (SqRed⁺ 54 5 (SqRed⁺ 53 1 y) +ₕ∙ SqRed⁺ 52 7 x)) ≡ false) where
              module J = R43FreeLoop.On W ψ kills
              private
                start final : typ W → typ M
                start w = 0ₖ 52 , a w , b w
                final w = 0ₖ 52 , u w , v w
                module L = J.Along {start} {final}
                link : Paths → L.Link
                link p w l = 0ₖ 52 , fst p l w , snd p l w
              abstract
                independent : (h : Last) (p q : Paths) → J.S.read (route p h) (route q h) ≡ false
                independent h p q = cong (fst ψ)
                    (R43FreeLoop.E.D.On.after W (initial p) (initial q) (λ w → step w ∙ h w))
                  ∙ L.invariant (link p) (link q)

    open import Cubical.Data.Nat using (ℕ; suc)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙; _+ₕ∙_)
    open import ProbeRotationColumns using (expression)
    open import ProbeR43Fibre using (module A; module Realize)
    open import ProbeR43Square using (Bridge; module With)
    open import ProbeR43Solution using (α; β; reduce; Form)
    open import TowerProbeComparison using (X)
    open import PointwiseAdem using (E)
    open import R43FoldClasses using (module D)
    open import ProbeWideMark using (character; kills)

    import Cubical.HITs.SetTruncation as ST
    open A using (W; π)

    private
      abstract
        reps : (k : ℕ) (u : fst (H X (suc k))) →
          T.∥ Σ[ x ∈ (typ X → E (suc k)) ] D.class k X x ≡ u ∥₁
        reps k = ST.elim (λ _ → isProp→isSet T.squash₁)
          (λ f → T.∣ fst f , D.pointed k X f ∣₁)

    module On (a : typ W → E 53) (b : typ W → E 54) where
      a₀ = D.class 52 W a
      b₀ = D.class 53 W b
      Options = Σ[ x ∈ (typ X → E 53) ] Σ[ y ∈ (typ X → E 54) ] Σ[ i ∈ Bool ] Σ[ j ∈ Bool ]
        (α (D.class 52 X x) i ≡ a₀) × (β (D.class 53 X y) j i ≡ b₀)

      abstract
        choose-reps : Form a₀ b₀ → T.∥ Options ∥₁
        choose-reps (x , y , i , j , p , q) = T.map2
          (λ { (v , e) (w , l) → v , w , i , j ,
            (cong (λ u → α u i) e ∙ p) , (cong (λ u → β u j i) l ∙ q) })
          (reps 52 x) (reps 53 y)

        possible : expression {W} a₀ b₀ ≡ 0ₕ∙ 60 → T.∥ Options ∥₁
        possible h = T.rec T.squash₁ choose-reps (reduce a₀ b₀ h)

      module For (h : Bridge) (o : Options) where
        module J = Realize h
        module F = R43FoldedPaths.On π J.first J.second (With.defect h) J.formula
        x = fst o
        y = fst (snd o)
        i = fst (snd (snd o))
        j = fst (snd (snd (snd o)))
        module R = F.For x y i j
        module P = R.From a b
        open R public using (Last; reduced)
        open P public using (Paths; End; route; backward)
        open P.Test character kills public using (independent)
        abstract
          paths : T.∥ Paths ∥₁
          paths = P.paths
            (F.B.left x i ∙ cong (λ z → coHomFun∙ 53 π (D.class 52 X x) +ₕ∙ scale W 53 z i)
              J.reads₁ ∙ fst (snd (snd (snd (snd o)))))
            (F.B.right y i j ∙ cong₂
              (λ t s → coHomFun∙ 54 π (D.class 53 X y) +ₕ∙
                (scale W 54 (SqRed⁺ 53 1 t) j +ₕ∙ scale W 54 s i))
              J.reads₁ J.reads₂ ∙ snd (snd (snd (snd (snd o)))))

          transfer : T.∥ End ∥₁ → T.∥ Last ∥₁
          transfer = T.map2 backward paths

  open import Cubical.Data.Bool using (Bool)
  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙; _+ₕ∙_)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
  open import AdamsTerms using (H; module At)
  open import SuspendedProjectiveClass using (K)
  import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
  open IsGroupHom

  open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
  open import PointwiseAdem using (E)
  open import TowerProbe using (G)
  open import TowerProbeComparison using (X; g)
  open import ProbeR43Fibre using (τ; ι; module A)
  open A using (W; π)
  open import ProbeRotationColumns using (expression)
  open import ProbeR43Primary using (source)
  open import ProbeR43NormalForm using (canonical)
  open import ProbeR43Square using (Bridge)
  open import ProbeR43Solution using (α; β)
  open import ProbeR43Balance using (obstruction)
  open import R43FoldClasses using (module D)
  open import FibreBinaryBoundary using (scale)
  import ProbeR43Section as S
  import ProbeR43Balance as Balance
  import R43Fold as F

  private
    abstract
      reads : (k : ℕ) (u : G →∙ K (suc k)) (x : fst (H G (suc k))) → ∣ u ∣₂ ≡ x →
        coHomFun∙ (suc k) π (D.class k X (fst (u ∘∙ g))) ≡ coHomFun∙ (suc k) source x
      reads k u x e = cong (coHomFun∙ (suc k) π) (D.pointed k X (u ∘∙ g))
        ∙ cong ∣_∣₂ (∘∙-assoc u g π) ∙ cong (coHomFun∙ (suc k) source) e

  Endpoint : Bridge → Bool → typ W → E 60
  Endpoint h i w = F.scale 60 (obstruction h w) i
  Null : Bridge → Bool → Type
  Null h i = (w : typ W) → Endpoint h i w ≡ 0ₖ 60

  module On (a : typ W → E 53) (b : typ W → E 54)
      (low : SqRed⁺ 53 2 (D.class 52 W a) ≡ 0ₕ∙ 55)
      (high : expression {W} (D.class 52 W a) (D.class 53 W b) ≡ 0ₕ∙ 60) where
    module A₀ = Folded.On a b
    open A₀ using (a₀; b₀; Options)
    private
      form = canonical a₀ b₀ high
      x = fst (fst form)
      y = fst (snd (fst form))
      j = snd (snd (snd (fst form)))
      u = fst (S.first x)
      v = fst (S.second y)
      module B = Balance.For x y
    index : Bool
    index = fst (snd (snd (fst form)))
    private
      abstract
        left : α (D.class 52 X (fst (u ∘∙ g))) index ≡ a₀
        left = cong (_+ₕ∙ scale W 53 τ index) (reads 52 u x (fst (snd (S.first x)))) ∙ fst (snd form)
        right : β (D.class 53 X (fst (v ∘∙ g))) j index ≡ b₀
        right = cong (_+ₕ∙ (scale W 54 (SqRed⁺ 53 1 τ) j +ₕ∙ scale W 54 ι index))
          (reads 53 v y (fst (snd (S.second y)))) ∙ snd (snd form)
        small : B.Low index
        small = cong (SqRed⁺ 53 2) (fst (snd form)) ∙ low
    options : Options
    options = fst (u ∘∙ g) , fst (v ∘∙ g) , index , j , left , right
    module AtBridge (h : Bridge) where
      module L = A₀.For h options
      abstract
        compare : (w : typ W) → L.reduced (fst π w) ≡ Endpoint h index w
        compare = B.compare h index small

        finish : Null h index → L.Last
        finish p w = compare w ∙ p w
        extract : L.Last → Null h index
        extract p w = sym (compare w) ∙ p w

open import Cubical.Data.Bool using (Bool; false)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
open import PointwiseAdem using (E; add)
open import EMTrackTest using (module At; module F)
import R43FoldClasses as Classes
open IsGroupHom
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
import EMTrackMark as Marks
import Cubical.HITs.SetTruncation as ST
open import Cubical.Data.Bool using (true)

open import ProbeWideMark using (W; π; character)
open import ProbeR43Square using (Bridge; module Choice)
open import ProbeR43Balance using (weight)
open ProbeR43Exact using (Endpoint; Null)
open import R43SecondarySquare using (row)
open import ProbeRotationColumns using (expression)
open import R43FoldClasses using (module D)
import ProbeR43MarkedResidual as Residual

module R = Marks.Over.AtTest 58 W character
private module A = At 58
module S = A.On W character
module Factor = EMTrackFactorization.On 58 W character
open Marks.Over 58 W using (origin)
open A.D.On W using (Track; before)

abstract
  endpoint : (h : Bridge) (i : Bool) → T.∥ Null h i ∥₁ → R.Null (Endpoint h i)
  endpoint h false p = R.fixed (λ _ → refl)
  endpoint h true p = Residual.On.mark h weight p

module On (a : typ W → E 53) (b : typ W → E 54)
    (low : SqRed⁺ 53 2 (D.class 52 W a) ≡ 0ₕ∙ 55)
    (high : expression {W} (D.class 52 W a) (D.class 53 W b) ≡ 0ₕ∙ 60) where
  start : typ W → E 60
  start w = row (a w) (b w)
  End = Track start origin
  private
    module J = ProbeR43Exact.On a b low high
    module With (h : Bridge) where
      module H₀ = J.AtBridge h
      module L = H₀.L
      mid : typ W → E 60
      mid w = L.reduced (fst π w)
      abstract
        second : (i : L.Paths) (p q : L.Last) → S.read (L.route i p) (L.route i q) ≡ S.read p q
        second i p q = cong (fst character) (before (L.P.initial i)
          (λ w → L.R.step w ∙ p w) (λ w → L.R.step w ∙ q w) ∙ before L.R.step p q)
        from : T.∥ End ∥₁ → R.Null start
        from e = Factor.Via.transfer {a = start} {b = mid} {c = origin} {I = L.Paths}
          L.paths L.route L.independent second
          (R.connect {a = mid} {b = Endpoint h J.index} {c = origin} (R.fixed H₀.compare)
            (endpoint h J.index (T.map H₀.extract (L.transfer e))))
  abstract
    mark : T.∥ End ∥₁ → R.Null start
    mark e = ST.rec {B = R.Null start} {A = Bridge} (R.level start origin)
      (λ h → With.from h e) Choice.chosen
