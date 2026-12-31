{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeRotationColumns where

-- The three middle observations act by loops of degrees 52, 53
-- and 54. On the z-coordinate only the last two are visible.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Bool using (Bool; false; true; Bool→Type×)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Susp using (north; south; merid; ΩSuspAdjointIso)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ∙_; coHomFun∙)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop; cup-loop∙; cup-suspend)
open import HopfInvariantOne.Geometry.SuspensionNormalization using (cup-suspension-standard)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMProduct)
open import TwentyRelativeDomain using (P; R; coordinates; K)
open import SteenrodChains using (Key; Chain; _#_; shift; all)
open import SteenrodBasisCoverage using (True)
open import AdamsTerms using (H; module At)
open import MarkedAdjointBoundary using (boundary; Σ₊)
import LoopIncidenceRows
open IsGroupHom

M = Product∙ (K 52) (Product∙ (K 53) (K 54))
L = EMProduct (coordinates P)
d : ℕ → ℕ
d i = 42 + shift P i

entry : (i : ℕ) → M →∙ K (d i)
entry 2 = fst , refl
entry 3 = (λ y → fst (snd y)) , refl
entry 4 = (λ y → snd (snd y)) , refl
entry _ = const∙ _ _

axis : M →∙ Ω L
fst axis y j i = cup-loop (d (fst i)) (fst (entry (fst i)) y) j
snd axis t j i = snd (cup-loop∙ (d (fst i)) ∘∙ entry (fst i)) t j

expression : {X : Pointed₀} → fst (H X 53) → fst (H X 54) → fst (H X 60)
expression u v = SqRed⁺ 56 4 (SqRed⁺ 54 2 (SqRed⁺ 53 1 u)) +ₕ∙
  (SqRed⁺ 55 5 (SqRed⁺ 54 1 v) +ₕ∙ SqRed⁺ 53 7 u)

value = expression {M} ∣ entry 3 ∣₂ ∣ entry 4 ∣₂

private
  module A = At M
  module C = A.Classes P 41 (λ i → ∣ entry i ∣₂) using (module Full; expression; homogeneous)
  module G = AbGroupStr (snd A.V)
  open C.Full using (read; term)
  tail : Chain → Chain
  tail (a ∷ b ∷ c ∷ l) = l
  tail _ = []

  ignored : Key → Bool
  ignored (0 # _) = true
  ignored (1 # _) = true
  ignored _ = false

  trivial : (t : Key) → True (ignored t) → term t ≡ G.0g
  trivial (0 # w) p = cong (A.R.Words.evaluate w) (pres1 (snd (A.R.embed (d 0)))) ∙ A.A.unit w
  trivial (1 # w) p = cong (A.R.Words.evaluate w) (pres1 (snd (A.R.embed (d 1)))) ∙ A.A.unit w

  trivial (suc (suc i) # w) ()

  cancel : (l : Chain) → True (all ignored l) → read l ≡ G.0g
  cancel [] g = refl
  cancel (t ∷ l) g = cong₂ G._+_ (trivial t (fst (Bool→Type× (ignored t) (all ignored l) g)))
    (cancel l (snd (Bool→Type× (ignored t) (all ignored l) g))) ∙ G.+IdL _

  rest : Chain → Chain
  rest [] = []
  rest (a ∷ l) = l

  abstract
    reads₁ : C.expression 11 (R 1) ≡ SqRed⁺ 52 1 ∣ entry 2 ∣₂
    reads₁ = A.R.faithful 53 _ _ (C.homogeneous 11 (R 1) tt
      ∙ cong (term (2 # (1 ∷ [])) G.+_) (cancel (rest (R 1)) tt)
      ∙ G.+IdR _ ∙ sym (A.R.word-agrees 52 (1 ∷ []) ∣ entry 2 ∣₂))

    reads₂ : C.expression 13 (R 2) ≡ SqRed⁺ 53 2 ∣ entry 3 ∣₂
    reads₂ = A.R.faithful 55 _ _ (C.homogeneous 13 (R 2) tt
      ∙ cong (term (3 # (2 ∷ [])) G.+_) (cancel (rest (R 2)) tt)
      ∙ G.+IdR _ ∙ sym (A.R.word-agrees 53 (2 ∷ []) ∣ entry 3 ∣₂))

    reads : C.expression 18 (R 3) ≡ value
    reads = A.R.faithful 60 _ _ (C.homogeneous 18 (R 3) tt
      ∙ cong₂ G._+_ (sym (A.R.word-agrees 53 (4 ∷ 2 ∷ 1 ∷ []) ∣ entry 3 ∣₂))
        (cong₂ G._+_ (sym (A.R.word-agrees 54 (5 ∷ 1 ∷ []) ∣ entry 4 ∣₂))
          (cong (term (3 # (7 ∷ [])) G.+_) (cancel (tail (R 3)) tt)
            ∙ G.+IdR _ ∙ sym (A.R.word-agrees 53 (7 ∷ []) ∣ entry 3 ∣₂))
        ∙ sym (pres· (snd (A.R.embed 60)) _ _))
      ∙ sym (pres· (snd (A.R.embed 60)) _ _))

  v : Σ₊ M →∙ L
  v = Iso.fun ΩSuspAdjointIso axis

  abstract
    column : (i : Fin 10) →
      ((λ x → fst v x i) , refl) ≡ cup-suspend (d (fst i)) (entry (fst i))
    fst (column i t) north = pt L i
    fst (column i t) south = pt L i
    fst (column i t) (merid y j) = fst axis y j i
    snd (column i t) = refl

module Read {X : Pointed₀} (q : X →∙ L)
  (fundamental : (i : ℕ) → fst (H L (suc (d i))))
  (coordinate : (i : Fin 10) → fundamental (fst i) ≡ ∣ ((λ x → x i) , refl) ∣₂) where
  private module A₀ = LoopIncidenceRows.Along {U = M} q v P 41 fundamental (λ i → ∣ entry i ∣₂)

  private
    abstract
      grade : A₀.RowsAgree
      grade i h = cong (coHomFun∙ (suc (d i)) v) (coordinate k)
        ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM (suc (d i))) refl ∙ column k)
        ∙ cup-suspension-standard (d i) ∣ entry i ∣₂
        where
        open import Cubical.Data.Nat.Order.Inductive using (<→<ᵗ)
        k : Fin 10
        k = i , <→<ᵗ h

  abstract
    restrict : (z : fiber∙ q →∙ K 60) →
      coHomFun∙ 61 A₀.E.evaluation (A₀.B.expression 18 (R 3))
        ≡ fst (A₀.D.connecting 60) ∣ z ∣₂ →
      ∣ z ∘∙ (boundary q ∘∙ axis) ∣₂ ≡ value
    restrict z e = cong (λ h → ∣ z ∘∙ (boundary q ∘∙ h) ∣₂) (sym (Iso.ret ΩSuspAdjointIso axis))
      ∙ A₀.Given.reads grade 18 ∣ z ∣₂ (R 3) tt e ∙ reads

    restrict₁ : (z : fiber∙ q →∙ K 53) →
      coHomFun∙ 54 A₀.E.evaluation (A₀.B.expression 11 (R 1))
        ≡ fst (A₀.D.connecting 53) ∣ z ∣₂ →
      ∣ z ∘∙ (boundary q ∘∙ axis) ∣₂ ≡ SqRed⁺ 52 1 ∣ entry 2 ∣₂
    restrict₁ z e = cong (λ h → ∣ z ∘∙ (boundary q ∘∙ h) ∣₂) (sym (Iso.ret ΩSuspAdjointIso axis))
      ∙ A₀.Given.reads grade 11 ∣ z ∣₂ (R 1) tt e ∙ reads₁

    restrict₂ : (z : fiber∙ q →∙ K 55) →
      coHomFun∙ 56 A₀.E.evaluation (A₀.B.expression 13 (R 2))
        ≡ fst (A₀.D.connecting 55) ∣ z ∣₂ →
      ∣ z ∘∙ (boundary q ∘∙ axis) ∣₂ ≡ SqRed⁺ 53 2 ∣ entry 3 ∣₂
    restrict₂ z e = cong (λ h → ∣ z ∘∙ (boundary q ∘∙ h) ∣₂) (sym (Iso.ret ΩSuspAdjointIso axis))
      ∙ A₀.Given.reads grade 13 ∣ z ∣₂ (R 2) tt e ∙ reads₂
