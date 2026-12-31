{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SimultaneousTransgression where

-- Read a transgression in the reverse direction. Any map
-- ΣM → L detecting db gives a map M → fib(q) detecting b,
-- with constant projection to X. The construction is geometric.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP; _×_)
open import Cubical.HITs.Susp using (Susp∙; north; south; merid; suspFun∙; ΩSuspAdjointIso)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
import HopfInvariantOne.Geometry.FiberCofiberEvaluation as Layer
import HopfInvariantOne.Geometry.CofiberCounit as Cone
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES

module Along {X L : Pointed₀} (q : X →∙ L) (M : Pointed₀) (n : ℕ) where
  private
    Y = fiber∙ q
    p : Y →∙ X
    p = fst , refl
    S = Susp∙ (typ M)
    module E = Layer.Evaluation q using (evaluation; layer)
    module D = LES.Sequence p ℤ/2 n using (module S; connecting)
    module H = Exact.Functor ℤ/2 (suc n) using (compose; homotopy)
    δ = Cone.connecting∙ (fst p)

    module Build (u : M →∙ Ω L) where
      arrow : M →∙ Y
      fst arrow x = pt X , sym (fst u x ∙ sym (snd q))
      snd arrow = ΣPathP (refl ,
        cong (λ z → sym (z ∙ sym (snd q))) (snd u) ∙ cong sym (sym (lUnit (sym (snd q)))))

      cone : S →∙ E.layer
      fst cone north = inl tt
      fst cone south = inr (pt X)
      fst cone (merid x i) = push (fst arrow x) i
      snd cone = refl

      adjoint = Iso.fun (ΩSuspAdjointIso {A = M} {B = L}) u

      top : (t : typ S) → fst (E.evaluation ∘∙ cone) t ≡ fst adjoint t
      top north = refl
      top south = snd q
      top (merid x i) j = compPath-filler (fst u x) (sym (snd q)) (~ j) i

      pinch : (t : typ S) → fst (δ ∘∙ cone) t ≡ fst (suspFun∙ (fst arrow)) t
      pinch north = refl
      pinch south = refl
      pinch (merid x i) = refl

      read : (b : coHomRed n ℤ/2 Y) (db : coHomRed (suc n) ℤ/2 L) →
        coHomFun∙ (suc n) E.evaluation db ≡ fst D.connecting b →
        coHomFun∙ (suc n) adjoint db ≡ fst D.S.up (coHomFun∙ n arrow b)
      read b db bd = sym (H.homotopy (E.evaluation ∘∙ cone) adjoint top db)
        ∙ sym (H.compose cone E.evaluation db) ∙ cong (coHomFun∙ (suc n) cone) bd
        ∙ H.compose cone δ (fst D.S.up b)
        ∙ H.homotopy (δ ∘∙ cone) (suspFun∙ (fst arrow)) pinch (fst D.S.up b)
        ∙ D.S.up-natural arrow b

  abstract
    realize : (b : coHomRed n ℤ/2 Y) (db : coHomRed (suc n) ℤ/2 L) →
      coHomFun∙ (suc n) E.evaluation db ≡ fst D.connecting b →
      (v : S →∙ L) → ¬ (coHomFun∙ (suc n) v db ≡ 0ₕ∙ (suc n)) →
      Σ[ w ∈ (M →∙ Y) ] (p ∘∙ w ≡ const∙ _ _) × (¬ (coHomFun∙ n w b ≡ 0ₕ∙ n))
    realize b db bd v h = B.arrow , ΣPathP (refl , sym (lUnit refl)) , λ z →
      h (cong (λ f → coHomFun∙ (suc n) f db) (sym (Iso.sec adj v)) ∙ B.read b db bd
        ∙ cong (fst D.S.up) z ∙ IsGroupHom.pres1 (snd (D.S.up {A = M})))
      where
      adj : Iso (M →∙ Ω L) (S →∙ L)
      adj = ΩSuspAdjointIso {A = M} {B = L}
      module B = Build (Iso.inv adj v)

  -- Read all transgressions along the same representative. The lifted
  -- map is independent of the degree and of the cohomology class.
  module At (v : S →∙ L) where
    private
      adj : Iso (M →∙ Ω L) (S →∙ L)
      adj = ΩSuspAdjointIso {A = M} {B = L}
      module B = Build (Iso.inv adj v) using (arrow; read)

    w : M →∙ Y
    w = B.arrow

    abstract
      projection : p ∘∙ w ≡ const∙ _ _
      projection = ΣPathP (refl , sym (lUnit refl))

      pull : (b : coHomRed n ℤ/2 Y) (db : coHomRed (suc n) ℤ/2 L) →
        coHomFun∙ (suc n) E.evaluation db ≡ fst D.connecting b →
        coHomFun∙ (suc n) v db ≡ fst D.S.up (coHomFun∙ n w b)
      pull b db bd = cong (λ f → coHomFun∙ (suc n) f db) (sym (Iso.sec adj v)) ∙ B.read b db bd
