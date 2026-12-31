{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenJamesDescent where

-- The exceptional cubic correction in the eight-letter fibre
-- preserves the Whitehead kernel. Thus a possible top-cell value
-- in stem seven has order at most two, and is a multiple of 120.

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms

private module JamesStageDescent where
  -- A postcomposition out of a suspension need not desuspend.
  -- It does when its bottom extends over J₂ and the top-cell
  -- ambiguity dies. The latter is tested on the Whitehead kernel
  -- in the fibre of any compatible James map.
  open import Cubical.Foundations.Prelude hiding (J; Lift; lift)
  open import Cubical.Foundations.HLevels using (isPropΠ)
  open import Cubical.Foundations.Pointed.Homogeneous
  open import Cubical.Foundations.Isomorphism using (Iso; invIso; isoToEquiv)
  open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit)
  open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; +-comm)
  open import Cubical.Data.Nat.Order using (_≤_)
  open import Cubical.Data.Sigma using (ΣPathP)
  open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
  open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin; sphere→Join)
  open import Cubical.HITs.Join using (join; inl)
  open import Cubical.HITs.Wedge using (fold⋁)
  open import Cubical.HITs.Susp using (north; south; merid; toSuspPointed; suspFunIdFun; congSuspEquiv)
  open import Cubical.HITs.Pushout.Base using (inr)
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'Iso; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; botᵣ)
  open import Cubical.Homotopy.Group.LES using (module π'LES)
  open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
  open import CofiberBottomComparison using (S; E; up; compose; natural; module Along)
  open import SuspendedClasses using (normalize)
  import StemSeven.RimRunSquare as Rim
  import JamesSquareExtension
  import MuJames
  open ST using (∣_∣₂)

  module At (r n : ℕ) where
    module R = Rim.At r using (module M; module W; compare)
    module M = R.M
    open M using (X; Y; stage; read; bottom; s; d)
    module D = M.InDegree (suc n) using (onto; realize)
    J : Pointed₀
    J = join (S₊ (suc r)) (S₊ (suc r)) , inl (ptSn (suc r))
    i : S₊∙ s →∙ J
    i = sphere→Join (suc r) (suc r) , refl
    a : J →∙ X
    a = (λ x → fold⋁ (M.J₂.W x)) , refl
    q = connecting∙ (fst a)

    private
      two : isConnected 2 (fst X)
      two = isConnectedSubtr 2 (suc r) (subst (λ k → isConnected k (fst X))
        (+-comm 2 (suc r)) (sphereConnected d))
      module Read = M.J₂.LoopComparison d (sphereConnected d) two using (bottom-is-suspension-unit)

      e : S (S₊∙ s) ≃∙ S J
      e = congSuspEquiv (isoToEquiv (invIso (IsoSphereJoin (suc r) (suc r)))) , refl
      switch = fst (π'Iso (suc n) e)

      abstract
        square : a ∘∙ i ≡ R.W.w
        square = R.compare

        point : PointedArrow.quotient a ≡ bottom
        point = ΣPathP (refl , sym (lUnit _))

        unit : read ∘∙ bottom ≡ toSuspPointed X
        unit = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt Read.bottom-is-suspension-unit)

        identity : up read ∘∙ E (PointedArrow.quotient a) ≡ idfun∙ Y
        identity = cong (λ j → up read ∘∙ E j) point ∙ sym (natural bottom read)
          ∙ cong up unit ∙ congr ∙ sym (normalize (suc r) (idfun∙ X)) ∙ ΣPathP (suspFunIdFun , refl)
          where
          congr : up (toSuspPointed X) ≡ suspMap (suc r) (idfun∙ X)
          congr = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x j) → refl }) , refl)

    Bottom = S₊∙ (suc n)
    Low = π'Gr n (S₊∙ s)
    src = suspMapπ'Hom {A = S₊∙ s} n
    module Lift (onto : isSurjective src) (z : S Bottom →∙ stage) where
      private
        f : fst Low → π' (2 + n) (S J)
        f x = fst switch (fst src x)

      abstract
        lift : T.∥ Σ[ b ∈ (Bottom →∙ S₊∙ s) ] E (i ∘∙ b) ≡ q ∘∙ z ∥₁
        lift = T.rec T.squash₁ (λ { (x , p) → step x
          (cong (fst switch) p ∙ secEq switch ∣ q ∘∙ z ∣₂) }) (onto (invEq switch ∣ q ∘∙ z ∣₂))
          where
          step : (x : fst Low) → f x ≡ ∣ q ∘∙ z ∣₂ →
            T.∥ Σ[ b ∈ (Bottom →∙ S₊∙ s) ] E (i ∘∙ b) ≡ q ∘∙ z ∥₁
          step = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → T.squash₁))) λ b p →
            T.map (λ t → b , t) (Iso.fun ST.PathIdTrunc₀Iso
              (cong ∣_∣₂ (compose b i ∙ cong (E i ∘∙_) (normalize n b)) ∙ p))

    module Over {B : Pointed₀} (h : Ω Y →∙ Ω B) (j : X →∙ π'LES.fib h)
        (base : (x : typ X) → fst (fst j x) ≡ fst (toSuspPointed X) x)
        (onto : isSurjective src) where
      private
        module C = MuJames.Factor h j a read (λ x → Read.bottom-is-suspension-unit x ∙ sym (base x))
          using (module Lift; a; factors)

        abstract
          boundary : (z : S Bottom →∙ stage) (b : Bottom →∙ S₊∙ s) → E (i ∘∙ b) ≡ q ∘∙ z →
            j ∘∙ (R.W.w ∘∙ b) ≡ const∙ _ _
          boundary z b path = cong (j ∘∙_) (cong (_∘∙ b) (sym square) ∙ ∘∙-assoc a i b)
            ∙ C.Lift.null (i ∘∙ b) (read ∘∙ z)
              (cong (C.a ∘∙_) path ∙ sym (∘∙-assoc C.a q z)
                ∙ cong (_∘∙ z) (sym C.factors) ∙ ∘∙-assoc h read z)

      module To (Z : Pointed₀)
          (kill : (b : Bottom →∙ S₊∙ s) → j ∘∙ (R.W.w ∘∙ b) ≡ const∙ _ _ →
            (u : S (S (S₊∙ s)) →∙ S Z) → ∣ u ∘∙ E (E b) ∣₂ ≡ 1π' (3 + n))
          (w : X →∙ Z) where
        private
          abstract
            top : (z : S Bottom →∙ stage) (u : S (S J) →∙ S Z) →
              ∣ u ∘∙ E (q ∘∙ z) ∣₂ ≡ 1π' (3 + n)
            top z u = T.rec (ST.squash₂ _ _) (λ { (b , t) →
              cong ∣_∣₂ (cong (u ∘∙_) (cong E (sym t ∙ compose b i) ∙ compose (E b) (E i))
                ∙ sym (∘∙-assoc u (E (E i)) (E (E b))))
              ∙ kill b (boundary z b t) (u ∘∙ E (E i)) }) (Lift.lift onto z)

            compare : (f : stage →∙ Z) → f ∘∙ bottom ≡ w → (z : S Bottom →∙ stage) →
              ∣ suspMap (suc r) w ∘∙ (up read ∘∙ E z) ∣₂ ≡ ∣ suspMap (suc n) (f ∘∙ z) ∣₂
            compare f p z = cong ∣_∣₂ (sym (∘∙-assoc v (up read) (E z)))
              ∙ Along.Once.compare a z (S Z) (top z) (v ∘∙ up read) (E f) low
              ∙ cong ∣_∣₂ (sym (compose z f) ∙ normalize (suc n) (f ∘∙ z))
              where
              v : Y →∙ S Z
              v = suspMap (suc r) w
              inc : X →∙ stage
              inc = PointedArrow.quotient a
              low : ∣ (v ∘∙ up read) ∘∙ E inc ∣₂ ≡ ∣ E f ∘∙ E inc ∣₂
              low = cong ∣_∣₂ (∘∙-assoc v (up read) (E inc) ∙ cong (v ∘∙_) identity
                ∙ ∘∙-idˡ v ∙ sym (normalize (suc r) w)
                ∙ cong E (sym p ∙ cong (f ∘∙_) (sym point)) ∙ compose inc f)

            readout : (z : S Bottom →∙ stage) →
              fst D.realize ∣ z ∣₂ ≡ ∣ up read ∘∙ E z ∣₂
            readout z = cong ∣_∣₂ (adjoint (read ∘∙ z) ∙ natural z read)
              where
              adjoint : (u : S Bottom →∙ Ω Y) → botᵣ {A = X} (2 + n) u ≡ up u
              adjoint u = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x j) → refl }) , refl)

        E₀ = suspMapπ'Hom {A = Z} (suc n)
        post = π'∘∙Hom (2 + n) (suspMap (suc r) w)

        abstract
          descend : 2 + n + 1 ≤ 3 · d → ∣ w ∘∙ R.W.w ∣₂ ≡ 1π' s →
            (x : π' (3 + n) Y) → isInIm E₀ (fst post x)
          descend conn p x = T.rec2 T.squash₁ (λ { (f , u) (z , t) →
            T.map (λ { (b , h) → b , h ∙ cong (fst post) t }) (factor f u z) })
            (JamesSquareExtension.At.extend r w p) (D.onto conn x)
            where
            factor : (f : stage →∙ Z) → f ∘∙ bottom ≡ w → (z : π' (2 + n) stage) →
              isInIm E₀ (fst post (fst D.realize z))
            factor f u = ST.elim (λ _ → isProp→isSet T.squash₁) λ z →
              T.∣ ∣ f ∘∙ z ∣₂ , sym (cong (fst post) (readout z) ∙ compare f u z) ∣₁

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StableStems.Range using (module Stem)
open import LowProducts using (η)
open import SixteenNineSize using (eighth-exponent)
open import SuspensionComposition using (module Along; module Post)
open import EightLetterPassage using (James; Agreement; extension)
open import EightLetterKernel using (module W; P)
open import CofiberBottomComparison using (E)
open import FourteenthOctonion using (module C)
import FourteenOctonionKernel as O
import EightLetterFibre
import EightLetterPassage
import OctonionicSignedColumn

open ST using (∣_∣₂)
open IsGroupHom

post = π'∘∙Hom 23 (η 5)
E₇ = suspMapπ'Hom {A = S₊∙ 7} 22
private
  module A = JamesStageDescent.At 6 21 using (module Over; src)
  module L = Along 21 14 using (E; computes)
  abstract
    onto : isSurjective A.src
    onto x = T.∣ invEq (fst (Stem.step 7 6)) x , secEq (fst (Stem.step 7 6)) x ∣₁

    extends : ∣ η 4 ∘∙ W.w ∣₂ ≡ 1π' 15
    extends = OctonionicSignedColumn.At.mono 14 _
      (Post.natural 14 7 6 (η 4) 1 ∣ W.w ∣₂ ∙ cong (fst (π'∘∙Hom 15 (η 5))) W.square-suspends-to-zero
        ∙ pres1 (snd (π'∘∙Hom 15 (η 5))))

  module With (h : James) (p : Agreement h) where
    open EightLetterFibre.On h p using (j; include)
    module D = A.Over h j (λ _ → refl) onto using (module To)
    abstract
      top : (b : S₊∙ 22 →∙ S₊∙ 15) → j ∘∙ (W.w ∘∙ b) ≡ const∙ _ _ →
        (u : S₊∙ 17 →∙ S₊∙ 8) → ∣ u ∘∙ E (E b) ∣₂ ≡ 1π' 24
      top b t u = let
        f = compGroupHom (L.E 2) (π'∘∙Hom 23 u)
        killed = EightLetterPassage.Over.preserve h p ∣ b ∣₂ (cong ∣_∣₂ t)
        order = O.reflects ∣ b ∣₂ (cong (fst O.project) killed ∙ pres1 (snd O.project))
        v , r = C.divide 1 120 refl ∣ b ∣₂ order
        G = π'Gr 23 (S₊∙ 8)
        in cong (fst (π'∘∙Hom 23 u)) (sym (L.computes 2 b))
          ∙ cong (fst f) (sym r) ∙ homPresℤ· f v (pos 120) ∙ multiply G (fst f v) 60 2
          ∙ cong (pos 60 ℤ[ G ]·_) (eighth-exponent _) ∙ rUnitℤ· G (pos 60)
    module By = D.To (S₊∙ 7) top (η 4)

abstract
  desuspend : (x : π' 24 (S₊∙ 9)) → isInIm E₇ (fst post x)
  desuspend x = T.rec T.squash₁ (λ { (h , p) → With.By.descend h p (0 , refl) extends x }) extension
