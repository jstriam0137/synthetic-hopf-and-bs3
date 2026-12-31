{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenCircleNine where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; _+_; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.CircleExponents using (Exponent)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)

private module FourteenCircleAttaching where
  open IsGroupHom

  -- π₂₂ of the preceding skeleton is killed by 6. In particular
  -- the 23-cell quotient admits a section after multiplication by 6.
  open import Cubical.Foundations.Equiv using (compEquiv; idEquiv; invEquiv)
  open import StemSeven.NineRunExcision using (up; c-up; cf-up; quotient; move-exp)
  open import StemSeven.PairCollapse using (pair)
  open import FourteenCircleLayer using (S; first)
  open import FourteenCirclePairs using (Incidence)
  open import StemSeven.TorsionTransfer using (inverse)
  open import StemSeven.EnhancedChain using (Enhanced)
  import StemSeven.MiddleDegree as Middle
  import FourteenCircleLayer as L
  import FourteenMooreExponent as M
  import MooreIncidence as Moore
  import LongMoorePairs as Old
  import EnhancedDegrees as D
  import FibreConeExcision

  private
    Size : ℕ → Type₀ → Type₀
    Size n A = Exponent n (π'Gr 21 (S A))

    module Extend (n : ℕ) {A : Type₀} (a : S₊ (4 + n) → A) (b : S₊ (5 + n) → P.cofib a)
        (c : isConnected 4 A) where
      open L.Pair n a b c using (B; f; g; i; Y; connected)
      module E = FibreConeExcision.Attachment 21 17 6 refl (c-up 14 4 c) i
        (isConnectedFunSubtr 7 12 _ (cf-up 14 5 f connected)) using (Y; j; kernel)
      G = π'Gr 21 (S B)
      j = π'∘∙Hom 21 E.j
      p = π'∘∙Hom 21 i
      abstract
        carry : (l h : ℕ) → Size l A → Exponent h (π'Gr 21 Y) → Size (l · h) B
        carry l h low high x = T.rec (ST.squash₂ _ _) (λ { (v , t) →
          multiply G x l h ∙ cong (pos l ℤ[ G ]·_) (sym t) ∙ send {n = l} p v (low v) })
          (E.kernel _ (homPresℤ· j x (pos h) ∙ target (fst j x)))
          where
          target : Exponent h (π'Gr 21 E.Y)
          target = move-exp 21 h (compEquiv (quotient 14 f (pair a b)) (invEquiv (quotient 14 g (idEquiv _))))
            (isConnectedSubtr 2 3 (Old.bottom (14 + n) (up 14 g))) (pt Y) high (pt E.Y)

    module Two (u : S₊ 3 → S₊ 3) where
      module A = M.At 19 15 (up 13 u) (11 , refl) using (b; bound)
      abstract
        size : Size 1 (P.cofib u)
        size = move-exp 21 1 (invEquiv (quotient 14 u (idEquiv _)))
          (isConnectedSubtr 2 3 (Old.bottom 12 (up 14 u))) (pt (P.cofib∙ (up 14 u)))
          (A.bound 1 1 (λ x → send {n = 1} A.b x (D.fifth 10 x)) (λ x _ → D.fourth 11 x))
          (pt (S (P.cofib u)))

    module Three (u : S₊ 5 → S₊ 5) where
      module A = M.At 19 17 (up 13 u) (15 , refl) using (module DegreeMap; G; H; bound)
      abstract
        size : Incidence 4 u 3 → Exponent 3 A.G
        size = T.rec (isPropΠ (λ _ → ST.squash₂ _ _)) λ { (p , q) →
          let module B = A.DegreeMap (14 , refl) (15 , refl) 3 (D.suspend-degree 14 4 3 (u , p) q)
          in A.bound 3 1 B.low (λ x t → cong (pos 1 ℤ[ A.H ]·_)
            (sym (snd (inverse 2 3 1 1 refl) A.H x (D.second 15 x))
              ∙ cong (pos 1 ℤ[ A.H ]·_) (B.high x t) ∙ rUnitℤ· A.H (pos 1)) ∙ rUnitℤ· A.H (pos 1)) }

    module Four (u : S₊ 7 → S₊ 7) where
      abstract
        size : Incidence 6 u 4 → Exponent 2 (π'Gr 21 (P.cofib∙ (up 14 u)))
        size = T.rec (isPropΠ (λ _ → ST.squash₂ _ _)) λ { (p , q) →
          Moore.Pair.First.first 19 (up 13 u) (19 , refl) (19 , refl)
            3 (D.suspend-degree 14 6 4 (u , p) q) (D.first 18) }

  module On (e : Enhanced) where
    open Enhanced e using (t; r₆; e₆; r₈; e₈; a₃; a₄; a₅; a₆; a₇)
    private
      module M₀ = Middle.On t r₆ e₆ r₈ e₈ using (degree₃; degree₄)
      module A₃ = L.Pair 0 a₄ a₅ (first a₃) using (B; g; next)
      module A₄ = L.Pair 2 a₆ a₇ A₃.next using (B; g)
    abstract
      three : Size 3 A₃.B
      three = Extend.carry 0 a₄ a₅ (first a₃) 1 3 (Two.size a₃) (Three.size A₃.g M₀.degree₃)
      six : Size 6 A₄.B
      six = Extend.carry 2 a₆ a₇ A₃.next 3 2 three (Four.size A₄.g M₀.degree₄)

private module FourteenCircleSection where
  open IsGroupHom

  -- A section of a single cell after multiplying by the order of
  -- its attaching class. Its action on the top sphere is the ordinary
  -- positive degree, not just its absolute value.
  open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.HITs.Susp using (north; south; merid)
  open import Cubical.Homotopy.Group.Base using (π'-comm)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import HigherStems.ScalarComposition using (degree; source-degree; pinchMultiple-class)
  open import StemSeven.CellCollapse using (collapse)
  open import StemSeven.TorsionTransfer using (module Torsion)
  open import FourteenSeventhProducts using (Stable; product)
  open import EnhancedDegrees using (suspend-map)
  import SuspensionComposition as Susp
  import SuspendedClasses
  import CellExponent
  import MooreIncidence as M
  open ST using (∣_∣₂)

  module Section {X : Pointed₀} (a : S₊∙ 22 →∙ X) (k : ℕ) where
    Y = P.cofib∙ (fst a)
    q : Y →∙ S₊∙ 23
    q = collapse , refl
    d = degree 21 k
    h = suspend-map 1 21 d
    null : Period k (π'Gr 21 X) ∣ a ∣₂ → T.∥ a ∘∙ d ≡ const∙ _ _ ∥₁
    null p = Iso.fun ST.PathIdTrunc₀Iso (source-degree 21 k a ∙ p)

    module With (t : a ∘∙ d ≡ const∙ _ _) where
      private
        cap : (x : S₊ 22) → Path (typ Y) (P.inr (fst a (fst d x))) (P.inr (pt X))
        cap x = cong P.inr (cong (λ u → fst u x) t)
        lift-map : S₊ 23 → typ Y
        lift-map north = P.inl tt
        lift-map south = P.inr (pt X)
        lift-map (merid x i) = (P.push (fst d x) ∙ cap x) i

        compare : (x : S₊ 23) → collapse (lift-map x) ≡ fst h x
        compare north = refl
        compare south = refl
        compare (merid x i) j = (cong-∙ collapse (P.push (fst d x)) (cap x)
          ∙ sym (rUnit (merid (fst d x)))) j i

      section : S₊∙ 23 →∙ Y
      section = lift-map , refl
      abstract
        value : (x : π' 30 (S₊∙ 23)) →
          fst (π'∘∙Hom 29 q) (fst (π'∘∙Hom 29 section) x) ≡ pos k ℤ[ π'Gr 29 (S₊∙ 23) ]· x
        value x = computation x ∙ M.Action.scale 21 28 (14 , refl) h
          (pos k , refl , Susp.Degree.preserves 21 1 d (pos k) (sym (pinchMultiple-class 21 k (idfun∙ _)))) x
          where
          computation : (v : π' 30 (S₊∙ 23)) →
            fst (π'∘∙Hom 29 q) (fst (π'∘∙Hom 29 section) v) ≡ fst (π'∘∙Hom 29 h) v
          computation = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
            SuspendedClasses.pointed (isConnectedSubtr 3 21 (sphereConnected 23))
              (q ∘∙ (section ∘∙ u)) (h ∘∙ u) (funExt λ y → compare (fst u y))

  Image : ℕ → Pointed₀ → Type₀
  Image n Y = (f : Y →∙ S₊∙ 16) (x : π' 30 Y) → Period n Stable (fst (π'∘∙Hom 29 f) x)

  module Lower {X : Pointed₀} (a : S₊∙ 22 →∙ X)
      (cx : isConnected 18 (typ X)) (low : Exponent 36 (π'Gr 29 X)) where
    private
      module A = CellExponent.At {X} 15 (fst a) (isConnectedSubtr 8 10 cx)
      module B = A.Exact 29 17 14 refl cx
        (isConnectedFunSubtr 15 8 _ (inrConnected 23 (λ _ → tt) (fst a) (isConnected→isConnectedFun 23 (sphereConnected 22)))) (snd a)
        using (G; inc; kernel; top)
      module W = Section a 6 using (module With; d; null)
      module G = GroupStr (snd B.G)
      module H = GroupStr (snd (π'Gr 29 (S₊∙ 23)))
      module V = GroupStr (snd Stable)
      scale = Torsion.scale Stable (π'-comm 28 {A = S₊∙ 16}) 36

      module For (t : a ∘∙ W.d ≡ const∙ _ _) (f : A.Y →∙ S₊∙ 16) where
        module L = W.With t using (section; value)
        y = π'∘∙Hom 29 L.section
        post = π'∘∙Hom 29 f
        read = compGroupHom post scale
        abstract
          small : (v : π' 30 (S₊∙ 23)) → isInKer read (fst y v)
          small v = multiply Stable (fst post (fst y v)) 18 2 ∙ cong (pos 18 ℤ[ Stable ]·_) (align v) ∙ rUnitℤ· Stable (pos 18)
            where
            align : (u : π' 30 (S₊∙ 23)) → Period 2 Stable (fst post (fst y u))
            align = ST.elim (λ _ → ST.isSetPathImplicit) λ w →
              cong (pos 2 ℤ[ Stable ]·_) (cong ∣_∣₂ (sym (∘∙-assoc f L.section w)))
              ∙ product (f ∘∙ L.section) ∣ w ∣₂

          zero : (x : fst B.G) → isInKer B.top x → isInKer read x
          zero x p = T.rec (V.is-set _ _) (λ { (v , e) →
            cong (fst read) (sym e) ∙ send {n = 36} post (fst B.inc v) (send {n = 36} B.inc v (low v)) })
            (B.kernel x p)

          result : (x : fst B.G) → Period 216 Stable (fst post x)
          result x = multiply Stable (fst post x) 36 6
            ∙ cong (fst scale) (sym (homPresℤ· post x (pos 6))) ∙ reduced
            where
            u : fst B.G
            u = pos 6 ℤ[ B.G ]· x
            z : π' 30 (S₊∙ 23)
            z = fst B.top x
            v : fst B.G
            v = fst y z
            reduced : isInKer read u
            reduced = sym (V.·IdR _) ∙ cong (fst read u V.·_)
                (sym (presinv (snd read) v ∙ cong V.inv (small z) ∙ GroupTheory.inv1g Stable))
              ∙ sym (pres· (snd read) u (G.inv v))
              ∙ zero (u G.· G.inv v) (pres· (snd B.top) u (G.inv v)
                ∙ cong₂ H._·_ (homPresℤ· B.top x (pos 6)) (presinv (snd B.top) v ∙ cong H.inv (L.value z))
                ∙ H.·InvR _)

    abstract
      bound : Period 6 (π'Gr 21 X) ∣ a ∣₂ → Image 216 A.Y
      bound p f x = T.rec (V.is-set _ _) (λ t → For.result t f x) (W.null p)

open IsGroupHom

-- The fifth incidence contributes no five-torsion to the image
-- of evaluation. Its bottom correction is a seventh-stem product.
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; idEquiv; invEquiv)
open import Cubical.Foundations.Univalence using (ua)
import Cubical.HITs.Truncation as Tr
open import StemSeven.NineRunExcision using (up; c-up; cf-up; quotient; move-exp)
open import StemSeven.PairCollapse using (inc; module Under; pair)
open import StemSeven.TorsionTransfer using (inverse)
open import FourteenCircleLayer using (S; move)
open FourteenCircleSection using (Image; module Lower)
open import FourteenSeventhProducts using (Stable)
open import EightIncidence using (Model; stages)
open import SevenIncidence using (Long)
open import StemSeven.EnhancedChain using (Enhanced)
import FourteenCircleLayer as L
import FourteenCircleAssembly as Chain
import FourteenCirclePairs as Pairs
import FourteenCircleImage as Eval
private module Early = FourteenCircleAttaching using (module On)
import FibreConeExcision
import LongMoorePairs as Old
import EnhancedDegrees as D
import CircleSixPair
open ST using (∣_∣₂)

private
  abstract
    transfer : {A : Type₀} (Y : Pointed₀) → A ≃ typ Y → isConnected 2 (typ Y) →
      Image 216 Y → (a : A) → Image 216 (A , a)
    transfer Y e c p = subst (λ X → (x : X) → Image 216 (X , x)) (sym (ua e))
      (λ y → Tr.rec (isPropΠ (λ _ → isPropΠ (λ _ → ST.squash₂ _ _)))
        (λ q → subst (λ z → Image 216 (typ Y , z)) q p) (fst (isConnectedPath 1 c (pt Y) y)))

    carry : {X Y Z : Pointed₀} (l h : ℕ) (i : X →∙ Y) (j : Y →∙ Z)
      (kernel : (x : π' 30 Y) → isInKer (π'∘∙Hom 29 j) x → isInIm (π'∘∙Hom 29 i) x) →
      Image l X → Exponent h (π'Gr 29 Z) → Image (l · h) Y
    carry {X} {Y} {Z} l h i j kernel low high f x = T.rec (ST.squash₂ _ _) (λ { (v , t) →
      multiply Stable (fst r x) l h ∙ cong (pos l ℤ[ Stable ]·_)
        (sym (homPresℤ· r x (pos h)) ∙ cong (fst r) (sym t) ∙ assoc v) ∙ low (f ∘∙ i) v })
      (kernel _ (homPresℤ· s x (pos h) ∙ high (fst s x)))
      where
      r : GroupHom (π'Gr 29 Y) Stable
      r = π'∘∙Hom 29 f
      s : GroupHom (π'Gr 29 Y) (π'Gr 29 Z)
      s = π'∘∙Hom 29 j
      assoc : (v : π' 30 X) → fst r (fst (π'∘∙Hom 29 i) v) ≡ fst (π'∘∙Hom 29 (f ∘∙ i)) v
      assoc = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ∣_∣₂ (sym (∘∙-assoc f i u))

  module Pair (n : ℕ) {A : Type₀} (a : S₊ (4 + n) → A) (b : S₊ (5 + n) → P.cofib a)
      (c : isConnected 4 A) where
    open L.Pair n a b c using (module E; B; Y; i; f; g)
    abstract
      step : (l h : ℕ) → Image l (S A) → Exponent h (π'Gr 29 Y) → Image (l · h) (S B)
      step l h low high = carry l h i E.j E.kernel low
        (move Y (compEquiv (quotient 14 f (pair a b)) (invEquiv (quotient 14 g (idEquiv _))))
          (isConnectedSubtr 2 3 (Old.bottom (14 + n) (up 14 g))) high (pt E.Y))

  module Fifth {A : Type₀} (a : S₊ 8 → A) (b : S₊ 9 → P.cofib a) (c : isConnected 4 A) where
    X = S (P.cofib a)
    Y = S (P.cofib b)
    i : X →∙ Y
    i = up 14 (inc b) , refl
    abstract
      con : isConnected 4 (P.cofib a)
      con = isConnectedFun→isConnected 4 (isConnectedFunCancel (inc a) (λ _ → tt) 3
        (isConnectedFunSubtr 3 6 _ (inrConnected 9 (λ _ → tt) a (isConnected→isConnectedFun 9 (sphereConnected 8))))
        (isConnected→isConnectedFun 4 c))
      ci : isConnectedFun 15 (fst i)
      ci = isConnectedFunSubtr 15 9 _ (cf-up 14 10 (inc b)
        (inrConnected 10 (λ _ → tt) b (isConnected→isConnectedFun 10 (sphereConnected 9))))
    module E = FibreConeExcision.Attachment 29 17 14 refl (c-up 14 4 con) i ci using (Y; j; kernel)

    abstract
      step : Exponent 36 (π'Gr 29 (S A)) → Exponent 6 (π'Gr 21 (S A)) → Image 432 Y
      step low order = carry 216 2 i E.j E.kernel bottom
        (move-exp 29 2 (quotient 14 (inc b) (Under.sphere b)) (isConnectedSubtr 2 23 (sphereConnected 24))
          (ptSn 24) (D.sixth 16) (pt E.Y))
        where
        bottom : Image 216 X
        bottom = transfer (P.cofib∙ (up 14 a)) (invEquiv (quotient 14 a (idEquiv _)))
          (isConnectedCofib 0 {f = up 14 a} (isConnectedFunCancel' (up 14 a) (λ _ → tt) 1
            (isConnected→isConnectedFun 2 (isConnectedSubtr 2 16 (c-up 14 4 c)))
            (isConnected→isConnectedFun 1 (isConnectedSubtr 1 22 (sphereConnected 22)))))
          (Lower.bound {S A} (up 14 a , refl) (c-up 14 4 c) low (order ∣ (up 14 a , refl) ∣₂)) (pt X)

module On (s : Model) where
  open Model s using (earlier; a₁₅)
  open Long earlier using (e; a₁₁; a₁₂; a₁₃; a₁₄)
  open Enhanced e using (a₈; a₉; a₁₀)
  open Chain.On s using (module A₄; module A₅; module A₆; module A₇; module A₈; four)
  module R = Eval.On.R s
  abstract
    five : Image 432 (S A₅.B)
    five = Fifth.step a₈ a₉ A₄.next four (Early.On.six e)
    six : Image 432 (S A₆.B)
    six = Pair.step 6 a₁₀ a₁₁ A₅.next 432 1 five (Pairs.Six.bound A₆.g (CircleSixPair.On.pointed earlier))
    seven : Image 432 (S A₇.B)
    seven = Pair.step 8 a₁₂ a₁₃ A₆.next 432 1 six (Pairs.Seven.bound A₇.g (Long.pointed earlier))
    eight : Image 864 (S A₈.B)
    eight = Pair.step 10 a₁₄ a₁₅ A₇.next 432 2 seven (Pairs.Eight.bound A₈.g (Model.pointed s))
    image : Eval.ImageExponent 864
    image x = T.rec (ST.squash₂ _ _) (λ { (v , p) →
      cong (pos 864 ℤ[ Stable ]·_) (sym p) ∙ eight R.f v }) (R.factors x)

abstract
  image : Eval.ImageExponent 864
  image x = T.rec (ST.squash₂ _ _) (λ s → On.image s x) stages

  nine : Eval.ImageExponent 9
  nine x = sym (snd (inverse 5 96 1 19 refl) Stable u
      (sym (multiply Stable v 5 9) ∙ Eval.odd x))
    ∙ cong (pos 1 ℤ[ Stable ]·_) (sym (multiply Stable v 96 9) ∙ image x)
    ∙ rUnitℤ· Stable (pos 1)
    where
    v : fst Stable
    v = fst Eval.E x
    u : fst Stable
    u = pos 9 ℤ[ Stable ]· v
