{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.RimVanishing where

import Cubical.HITs.PropositionalTruncation as T

private
  module RimRunRead where
    -- The stable value of a sphere read through the loop space. The
    -- remaining suspension preserves the vanishing of the triple.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.GroupoidLaws using (rUnit; rCancel)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected; isConnectedPathSⁿ)
    open import Cubical.HITs.Susp using (Susp; Susp^'; north; south; merid; suspFun)
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.Truncation as Tr
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Group.Base
    open import Cubical.Homotopy.Group.SuspensionMap using (botᵣ; suspMap; suspMapπ'Hom)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import StemSeven.CircleExponents using (Exponent)
    open import StemSeven.ProjectiveExtension using (L; module Sphere)
    open import StemSeven.FourthThrough using (module At; module Four)
    open import StemSeven.EtaPre using (module With)
    open import StemSeven.MooreLow using (eight-seven)
    open import StemSeven.NineRunExcision using (up; compose)

    open import StemSeven.RimRunReduce using (G; view)
    open import StemSeven.TripleRead using (E; two)
    open import StemSeven.FromThree using (S)

    private
      F = compGroupHom two (compGroupHom
        (compGroupHom (suspMapπ'Hom {A = S₊∙ 5} 11) (suspMapπ'Hom {A = S₊∙ 6} 12))
        (suspMapπ'Hom {A = S₊∙ 7} 13))
      tail = suspMapπ'Hom {A = S₊∙ 8} 14

    private
      adj : {A : Type₀} → (A → L) → Susp A → S₊ 3
      adj f north = ptSn 3
      adj f south = ptSn 3
      adj f (merid x i) = f x i

    evaluate : {A : Type₀} → (A → L) → Susp^' 5 A → S₊ 7
    evaluate f = up 4 (adj f)

    private
      abstract
        represented : (f : S₊ 9 → L) → T.∥ Σ[ r ∈ (S₊∙ 10 →∙ S₊∙ 3) ]
          Σ[ q ∈ fst r ≡ adj f ] ST.∣ r ∣₂ ≡ Sphere.value 8 f ∥₁
        represented f = Tr.rec T.squash₁ (λ e →
          let r = botᵣ {A = S₊∙ 2} 9 ((λ x → f x ∙ sym (f (ptSn 9))) , rCancel _)
              h : fst r ≡ adj f
              h = funExt λ { north → refl ; south → refl
                           ; (merid x i) → λ j → (cong (λ z → f x ∙ sym z) e ∙ sym (rUnit (f x))) j i }
          in T.∣ r , h , refl ∣₁)
          (fst (isConnectedPath 1 (isConnectedSubtr 2 1 (isConnectedPathSⁿ 2 (ptSn 3) (ptSn 3)))
            (f (ptSn 9)) refl))

        five : (r : S₊∙ 10 →∙ S₊∙ 3) → fst F ST.∣ r ∣₂ ≡ ST.∣ up 5 (fst r) , refl ∣₂
        five r =
          let a = suspMap 9 r
              b = suspMap 10 a
              c = suspMap 11 b
              d = suspMap 12 c
          in cong ST.∣_∣₂ (sym (With.to-normal d) ∙ cong With.straight
            (sym (With.to-normal c) ∙ cong With.straight
            (sym (With.to-normal b) ∙ cong With.straight
            (sym (With.to-normal a) ∙ cong With.straight (sym (With.to-normal r))))))

        identify : {A : Type₀} (f : A → L) (y : S₊ 9 → A) →
          fst F (Sphere.value 8 (f ∘ y)) ≡ view (evaluate f ∘ up 5 y)
        identify f y = T.rec (ST.squash₂ _ _) (λ { (r , h , q) →
          let l : adj (f ∘ y) ≡ adj f ∘ suspFun y
              l = funExt λ { north → refl ; south → refl ; (merid a i) → refl }
              eq = cong (up 4) (h ∙ l) ∙ compose 4 (adj f) (suspFun y)
          in cong (fst F) (sym q) ∙ five r ∙ cong view eq }) (represented (f ∘ y))

    abstract
      read : {A : Type₀} (f : A → L) (y : S₊ 9 → A) →
        pos 3 ℤ[ G ]· view (evaluate f ∘ up 5 y) ≡ 1π' 15 →
        fst E (pos 3 ℤ[ S ]· Sphere.value 8 (f ∘ y)) ≡ 1π' 16
      read f y p = cong (fst tail) (homPresℤ· F (Sphere.value 8 (f ∘ y)) (pos 3)
        ∙ cong (pos 3 ℤ[ G ]·_) (identify f y) ∙ p) ∙ IsGroupHom.pres1 (snd tail)

private
  module RimRunLift where
    -- Surjectivity of suspension in dimension 9 forces the collapse
    -- J₂(S⁴) → S⁸ to kill every map from a nine-sphere.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Equiv using (invEq; retEq)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
    import Cubical.HITs.Truncation as Tr
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Group.Base
    open import Cubical.Algebra.Group.Morphisms using (isSurjective)
    open import StemSeven.LowerRims using (module A)
    import StemSeven.JamesReading as J

    private
      module M = J.M
      module N = M.InDegree 8
      j = fst M.read
      e = fst (N.equiv (1 , refl))
      collapse = fst J.collapse

      abstract
        point : (x y : typ M.stage) → T.∥ x ≡ y ∥₁
        point x y = Tr.rec T.squash₁ (λ p → Tr.rec T.squash₁ (λ t → T.∣ fst t ∣₁)
          (fst (isConnectedCong 1 j (isConnectedFunSubtr 2 10 j M.read-connected)
            {a₀ = x} {a₁ = y} p)))
          (fst (isConnectedPath 1 (isConnectedPath 2 (isConnectedSubtr 3 3 (sphereConnected 5))
            _ _) (j x) (j y)))

        inject : (x y : π' 9 M.stage) → fst N.realize x ≡ fst N.realize y → x ≡ y
        inject x y p = sym (retEq e x) ∙ cong (invEq e) p ∙ retEq e y

        killed : (u : π' 9 M.stage) → isSurjective A.E →
          ST.map (λ f → collapse ∘ fst f) u ≡ ST.∣ (λ _ → ptSn 8) ∣₂
        killed u onto = T.rec (ST.squash₂ _ _) (λ { (x , p) →
          cong (ST.map (λ f → collapse ∘ fst f))
            (inject u (fst (M.Q.A→B 8) x) (sym p ∙ sym (N.realize-bottom x))) ∙ bottom x })
          (onto (fst N.realize u))
          where
          bottom : (x : π' 9 M.X) → ST.map (λ f → collapse ∘ fst f)
            (fst (M.Q.A→B 8) x) ≡ ST.∣ (λ _ → ptSn 8) ∣₂
          bottom = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

    abstract
      vanish : isSurjective A.E → (y : S₊ 9 → typ J.stage) →
        T.∥ fst J.collapse ∘ y ≡ (λ _ → ptSn 8) ∥₁
      vanish onto y = T.rec T.squash₁ (λ p → Iso.fun ST.PathIdTrunc₀Iso
        (killed ST.∣ y , p ∣₂ onto)) (point (y (ptSn 9)) (pt M.stage))

private
  module RimRunTop where
    -- A degree-eight class on R restricts on any eight-dimensional
    -- complex through the James collapse of J₂(S⁴). The latter kills π₉.
    open import Cubical.Foundations.Prelude hiding (lift)
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Equiv using (fiber)
    open import Cubical.Data.Int using (pos)
    open import Cubical.HITs.Sn using (S₊; ptSn)
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Connected
    open import Cubical.Algebra.Group.Morphisms using (isSurjective)
    open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
    open import Cubical.ZCohomology.Base
    open import Cubical.ZCohomology.GroupStructure
    import SyntheticGeometry.Cellular.HomotopyDimension as D
    open import StemSeven.MooreJamesCell using (R)
    open import StemSeven.LowerRims using (module A)
    open import StemSeven.JamesPowers using (mul)
    import StemSeven.LoopPower as H
    import StemSeven.JamesQuadratic as Q
    import StemSeven.JamesReading as J
    import StemSeven.RimRunClasses as C
    open import StemSeven.RimRunJames using (extension)
    open import StemSeven.RimRunGenerator using (generate; π)
    open import StemSeven.RimRunFactor using (inherit; τ)
    open RimRunLift using (vanish)

    module On {X : Type₀} (dim : D.Dimension ℓ-zero 8 X) (r : X → R)
      (u : X → S₊ 8) (c : coHom 8 R) (eq : ST.∣ τ ∘ u ∣₂ ≡ coHomFun 8 r c) where
      private
        j = fst J.read-word
        w : coHom 8 (S₊ 8)
        w = ST.∣ Q.top-operation ∣₂
        module With (h : C.U →∙ C.V) (a : C.Agreement h) where
          open C.On h a using (b; relation)
          p = generate b relation c
          k = fst p
          v = fst h ∘ π ∘ r
          Section = (x : X) → fiber j (v x)
          g : Section → X → typ J.stage
          g s = fst ∘ s
          f : Section → X → S₊ 8
          f s = fst J.collapse ∘ g s
          abstract
            lift : T.∥ Section ∥₁
            lift = dim (λ x → fiber j (v x)) (λ x → isConnectedSubtr 9 3 (J.M.read-connected (v x)))

            formula : (s : Section) → coHomFun 8 r (coHomFun 8 π b) ≡ coHomFun 8 (f s) w
            formula s = cong ST.∣_∣₂ (funExt λ x → cong H.quadratic (sym (snd (s x)))
              ∙ H.quadratic-stage (g s x) ∙ sym (Q.through-collapse (g s x)))

            compare : (s : Section) → ST.∣ τ ∘ u ∣₂ ≡ coHomFun 8 (f s) (mul k w)
            compare s = eq ∙ cong (coHomFun 8 r) (snd p)
              ∙ homPresℤ· (coHomMorph 8 r) (coHomFun 8 π b) (pos k)
              ∙ cong (mul k) (formula s) ∙ sym (homPresℤ· (coHomMorph 8 (f s)) w (pos k))

            kill : isSurjective A.E → (y : S₊ 9 → X) → T.∥ u ∘ y ≡ (λ _ → ptSn 8) ∥₁
            kill onto y = T.rec T.squash₁ (λ s → inherit dim u (f s) (mul k w) (compare s) y
              (vanish onto (g s ∘ y))) lift

      abstract
        project : isSurjective A.E → (y : S₊ 9 → X) → T.∥ u ∘ y ≡ (λ _ → ptSn 8) ∥₁
        project onto y = T.rec T.squash₁ (λ { (h , a) → With.kill h a onto y }) extension

private
  module RimRunSeven where
    -- The H⁸ class of the top collapse extends over the nine-skeleton
    -- by the enhanced chain, hence over the total space by connectivity.
    -- Its vanishing test compresses every S⁹ → X₈ into X₇.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Equiv using (fiber; retEq; invEq)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Data.Int using (pos)
    open import Cubical.HITs.Sn using (S₊; ptSn; sphereConnected)
    open import Cubical.HITs.Susp using (merid)
    import Cubical.HITs.Pushout as P
    import Cubical.HITs.Truncation as Tr
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
    open import Cubical.ZCohomology.Base
    open import Cubical.ZCohomology.GroupStructure
    import SyntheticGeometry.Cellular.HomotopyDimension as Dim
    open import StemSeven.ProjectiveExtension using (L; module Sphere)
    open import StemSeven.MooreJamesCell using (R)
    open import StemSeven.PairCollapse using (inc; collapse; module Under)
    open import StemSeven.EnhancedChain using (Enhanced)
    open import StemSeven.SquareTests using (Four; onto-A)
    open import StemSeven.FromThree using (S)
    open import StemSeven.RimRunFactor using (τ)
    import StemSeven.CellChain as Cells
    import StemSeven.NineRunLift as N
    import StemSeven.ChainEight as J

    module For (e : Enhanced) where
      open Enhanced e
      open Cells.On t using (link; covers; dim)
      open N.On e using (X₇; X₈; c₇)
      read₇ : X₇ → L
      read₇ = J.For.read₈ t ∘ inc a₇
      Reaches : fst S → Type₀
      Reaches x = T.∥ Σ[ z ∈ (S₊ 9 → X₇) ] Sphere.value 8 (read₇ ∘ z) ≡ x ∥₁

      private
        read₉ = link ∘ inc a₉
        read₈ = read₉ ∘ inc a₈
        abstract
          conn : isConnectedFun 10 read₉
          conn = isConnectedComp link (inc a₉) 10 covers
            (inrConnected 10 (λ _ → tt) a₉ (isConnected→isConnectedFun 10 (sphereConnected 9)))

        d = elim.isIsoPrecompose read₉ 10 (λ _ → coHomK 8 , Tr.isOfHLevelTrunc 10) conn
        cls : coHom 8 R
        cls = ST.∣ Iso.inv d (τ ∘ r₈) ∣₂
        abstract
          eq : ST.∣ τ ∘ collapse ∣₂ ≡ coHomFun 8 read₈ cls
          eq = cong ST.∣_∣₂ (funExt λ x → sym
            (funExt⁻ (Iso.sec d (τ ∘ r₈)) (P.inr x) ∙ cong τ (e₈ x)))

        module M = RimRunTop.On dim read₈ collapse cls eq
        module BM = BlakersMassey□ (λ (_ : X₇) → tt) (inc a₇) 3 7
          (isConnected→isConnectedFun 4 c₇)
          (inrConnected 8 (λ _ → tt) a₇ (isConnected→isConnectedFun 8 (sphereConnected 7)))

      abstract
        relative : Four → (y : S₊ 9 → X₈) → T.∥ Σ[ z ∈ (S₊ 9 → X₇) ] inc a₇ ∘ z ≡ y ∥₁
        relative four y = T.rec T.squash₁ (λ p →
          let E = Under.sphere a₇
              q : (x : S₊ 9) → Path (P.cofib (inc a₇)) (P.inl tt) (P.inr (y x))
              q x = sym (retEq E _) ∙ cong (invEq E) (sym (Under.law a₇ (y x) ∙ funExt⁻ p x ∙ merid (ptSn 7)))
                ∙ retEq E _
          in T.map (λ h → (λ x → fst (h x)) , funExt λ x → cong (snd ∘ fst) (snd (h x)))
            (Dim.sphere 9 (λ x → fiber BM.toPullback ((tt , y x) , q x))
              (λ x → BM.isConnected-toPullback ((tt , y x) , q x))))
          (M.project (onto-A four) y)

        seven : Four → (x : fst S) → J.For.Reaches t x → Reaches x
        seven four x = T.rec T.squash₁ (λ { (y , p) → T.map (λ { (z , q) → z ,
          cong (Sphere.value 8) (cong (J.For.read₈ t ∘_) q) ∙ p }) (relative four y) })

private
  module RimRunFinish where
    -- If the seven-cell splits off after two suspensions, multiplication
    -- by fifteen kills every stabilized class coming from π₁₀(S³).
    open import Cubical.Foundations.Prelude
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.HITs.Susp using (north)
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Group.Base using (1π')
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
    open import StemThree.TwoPrimaryReadout using (multiply)
    open import StemSeven.EnhancedChain using (Enhanced; stages)
    open import StemSeven.BinaryPeriod using (NineFive; module Using)
    open import StemSeven.FromThree using (S)
    open import StemSeven.TripleRead using (E)
    open import StemSeven.LowerStableStems using (Fifth)
    open import StemSeven.RimRunBottom public using (Last)
    open import StemSeven.SquareTests using (Four)
    open import StemSeven.NineRunExcision using (up)
    open RimRunRead using (evaluate; read)

    import StemSeven.RimRunReduce as Reduce
    import StemSeven.JamesEight as Eight

    Split : Type₀
    Split = (e : Enhanced) → T.∥ up 2 (Enhanced.a₆ e) ≡ (λ _ → north) ∥₁

    Zero : Type₀
    Zero = (x : fst S) → fst E (pos 15 ℤ[ S ]· x) ≡ 1π' 16

    private
      module For (e : Enhanced) where
        open RimRunSeven.For e
        module R = Reduce.For e
        abstract
          zero : R.Split → NineFive → Fifth → Last → Four → Zero
          zero s low five last p x = T.rec (ST.squash₂ _ _) (λ { (y , q) →
            cong (fst E) (multiply S x 3 5 ∙ cong (pos 3 ℤ[ S ]·_) (sym q))
              ∙ read read₇ y (R.kill s (Using.six e low) five last (evaluate read₇) (up 5 y)) })
            (seven p _ (Eight.For.times-five (Enhanced.t e) x))

    abstract
      kill : Split → NineFive → Fifth → Last → Four → Zero
      kill s low five last p x = T.rec (ST.squash₂ _ _)
        (λ e → For.zero e (s e) low five last p x) stages

-- The image used in BinaryControl has just one value.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemThree.FiniteFamilyBound using (ImageBound)
open import StemSeven.FromThree using (S)
open import StemSeven.TripleRead using (E)
open import StemSeven.FourthStem using (q; chart; eta-onto)
open import StemSeven.FifthStem using (fifth-stem; postcompose)
open import StemSeven.ThirdPrimary using (covers)
open import StemSeven.TwoRims using (four)
import StemSeven.NineRunShort as N

import StemSeven.MooreLow as M

abstract
  split : RimRunFinish.Split
  split = N.split covers

  vanishes : RimRunFinish.Zero
  vanishes = RimRunFinish.kill split (M.On.nine-five q chart eta-onto) fifth-stem postcompose four

  singleton : ImageBound 1 (λ x → fst E (pos 15 ℤ[ S ]· x))
  singleton n f = T.∣ (λ _ → fzero) , (λ i j _ → vanishes (f i) ∙ sym (vanishes (f j))) ∣₁
