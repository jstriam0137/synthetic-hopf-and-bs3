{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CubicRowHeads where

-- Compatible choices of the signed seventh-stem letters over the
-- three spheres in the diagram. A single suspension reverses the
-- bracket sign, and hence so do three consecutive suspensions.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T

private module CubicRowSigns where
  -- A common representative in the seventh stem, chosen so that
  -- all three placements have their exact signs before passing to
  -- any quotient. Multiplication by 160 fixes a class of order three
  -- and kills the possible changes by three times an arbitrary class.

  open import HigherStems.ScalarComposition using (degree; source-degree; pinchMultiple-class)

  private module TodaScalarRow where
    -- Precomposing the second map by a scalar can scale both end
    -- brackets at once, with exactly the same nullhomotopy in the two.
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Nat.Base using (ℕ; suc)
    open import Cubical.Homotopy.Group.Base using (π'Gr)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
    open import HigherStems.SuspendedDegree using (ordinary-source-degree)
    import HigherStems.Toda as Toda
    import HigherStems.TodaNaturality as Natural
    import TodaLifting
    open ST using (∣_∣₂)

    module Over {A B : Pointed₀} {n : ℕ} (d : A →∙ A) (f : B →∙ A) (g : S₊∙ (suc n) →∙ B)
      (h : S₊∙ (suc n) →∙ S₊∙ (suc n)) (k : ℕ) where
      s = degree n k
      g' = g ∘∙ s
      G = π'Gr (suc n) A
      module L = Toda.Bracket d f g
      module R = Toda.Bracket f g h
      module L' = Toda.Bracket d f g'
      module R' = Toda.Bracket f g' h

      record Vary (v : S₊∙ (suc n) →∙ B) : Type₀ where
        module L₁ = Toda.Bracket d f v
        module R₁ = Toda.Bracket f v h
        field
          t : L₁.LeftNull
          l : L₁.RightNull
          r : R₁.RightNull
          left : L.Candidate
          right : R.Candidate
          first : L₁.value (t , l) ≡ pos k ℤ[ G ]· fst left
          last : R₁.value (l , r) ≡ pos k ℤ[ G ]· fst right

      module At (commute : h ∘∙ s ≡ s ∘∙ h)
        (x : L.LeftNull) (y : L.RightNull) (z : R.RightNull) where
        private
          module P = Natural.Pre d f g s
          module Q = Natural.Pre f g h s
          module A₁ = Natural.ReplaceRight f g commute
          module A₂ = TodaLifting.Right f g s h
          z' = Q.right-null z
          z'' = A₁.right-null z'

        open Vary
        abstract
          choose : Vary g'
          t choose = x
          l choose = P.right-null y
          r choose = A₂.right-null z''
          left choose = L.from-choices (x , y)
          right choose = R.from-choices (y , z)
          first choose = sym (P.value-natural (x , y)) ∙ ordinary-source-degree n k (L.representative x y)
          last choose = cong ∣_∣₂ (A₂.representative y z'')
            ∙ sym (A₁.value-natural (y , z')) ∙ sym (Q.value-natural (y , z))
            ∙ ordinary-source-degree n k (R.representative y z)

      abstract
        obtain : ∣ h ∘∙ s ∣₂ ≡ ∣ s ∘∙ h ∣₂ → T.∥ L.Candidate ∥₁ → T.∥ R.Candidate ∥₁ → T.∥ Vary g' ∥₁
        obtain e i j = T.rec3 T.squash₁ (λ p u v → T.map2 (λ x y →
          At.choose p (fst (fst x)) (snd (fst x)) (snd (fst y))) (snd u) (snd v))
          (Iso.fun ST.PathIdTrunc₀Iso e) i j

      abstract
        normalize : ∣ g' ∣₂ ≡ ∣ g ∣₂ → ∣ h ∘∙ s ∣₂ ≡ ∣ s ∘∙ h ∣₂ →
          L.Candidate → R.Candidate → T.∥ Vary g ∥₁
        normalize eq comm l r = T.map2 (subst Vary)
          (Iso.fun ST.PathIdTrunc₀Iso eq) (obtain comm T.∣ l ∣₁ T.∣ r ∣₁)

  open import Cubical.Data.Nat using (ℕ; suc; _+_; _∸_)
  open import Cubical.Data.Nat.Order using (_≤_)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm; 1π')
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemSeven.TorsionTransfer using (module Torsion)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import HigherStems.SuspendedDegree using (suspended-source-degree)
  open import SeventhSigns using (module At; F)
  open TodaScalarRow using (module Over)
  import HigherStems.Toda as Toda
  import HigherStems.TodaNaturality as Natural
  import HigherStems.TodaNullVariation as Variation
  import MooreIncidence as M₀
  import TodaCoset
  open ST using (∣_∣₂)
  open IsGroupHom

  abstract
    fixed : (G : Group₀) (x : fst G) → pos 3 ℤ[ G ]· x ≡ GroupStr.1g (snd G) →
      pos 160 ℤ[ G ]· x ≡ x
    fixed G x t = cong (x ·_) (multiply G x 53 3 ∙ cong (pos 53 ℤ[ G ]·_) t ∙ rUnitℤ· G _) ∙ ·IdR x
      where open GroupStr (snd G)
    commute : (n : ℕ) → ∣ degree n 3 ∘∙ degree n 160 ∣₂ ≡ ∣ degree n 160 ∘∙ degree n 3 ∣₂
    commute n = source-degree n 160 (degree n 3)
      ∙ cong (pos 160 ℤ[ G ]·_) (sym (pinchMultiple-class n 3 u))
      ∙ sym (multiply G ∣ u ∣₂ 160 3)
      ∙ multiply G ∣ u ∣₂ 3 160
      ∙ cong (pos 3 ℤ[ G ]·_) (pinchMultiple-class n 160 u)
      ∙ sym (source-degree n 3 (degree n 160))
      where
      G : Group₀
      G = π'Gr n (S₊∙ (suc n))
      u : S₊∙ (suc n) →∙ S₊∙ (suc n)
      u = idfun∙ (S₊∙ (suc n))

  module AtSign (k : ℕ) (a : F k) (b : F (3 + k)) (s : At.Signs k a b) where
    open At k a b
    module S = Signs s
    α = pos 2 ℤ[ G ]· S.y
    module P = Over l a b r 160
    private
      read = Torsion.scale G (π'-comm (14 + k) {A = S₊∙ (9 + k)}) 80
      two = Torsion.scale G (π'-comm (14 + k) {A = S₊∙ (9 + k)}) 2

    module Exact (range : 1 ≤ ((7 + k) + (8 + k) ∸ (14 + k)))
      (range' : 1 ≤ ((7 + k) + (8 + k) ∸ (10 + k)))
      (period : (z : fst G) → pos 240 ℤ[ G ]· z ≡ A.1g)
      (low : isContr (fst (π'Gr (12 + k) (S₊∙ (9 + k)))))
      (high : isContr (fst (π'Gr (15 + k) (S₊∙ (12 + k)))))
      (ta : pos 3 ℤ[ π'Gr (11 + k) (S₊∙ (9 + k)) ]· ∣ a ∣₂ ≡ 1π' (12 + k))
      (tb : pos 3 ℤ[ π'Gr (14 + k) (S₊∙ (12 + k)) ]· ∣ b ∣₂ ≡ 1π' (15 + k)) where
      private
        module CL = TodaCoset.For l a b
        module CM = TodaCoset.For a m b
        module CR = TodaCoset.For a b r

        abstract
          scale : (u : ℕ) (z : fst G) →
            fst (π'∘∙Hom (15 + k) (degree (8 + k) u)) z ≡ pos u ℤ[ G ]· z
          scale u = M₀.Action.scale (7 + k) (14 + k) range {u} (degree (8 + k) u)
            (pos u , refl , sym (pinchMultiple-class (8 + k) u (idfun∙ _)))

          fixes : ∣ degree (8 + k) 160 ∘∙ a ∣₂ ≡ ∣ a ∣₂
          fixes = M₀.Action.scale (7 + k) (10 + k) range' {160} (degree (8 + k) 160)
            (pos 160 , refl , sym (pinchMultiple-class (8 + k) 160 (idfun∙ _))) ∣ a ∣₂ ∙ fixed _ _ ta

          kill : (z : fst G) → pos 80 ℤ[ G ]· (pos 3 ℤ[ G ]· z) ≡ A.1g
          kill z = sym (multiply G z 80 3) ∙ period z

          pre : (z : fst G) → fst CR.pre z ≡ pos 3 ℤ[ G ]· z
          pre = ST.elim (λ _ → ST.isSetPathImplicit) (suspended-source-degree (14 + k) 3)

        module EL = CL.Read read
          (λ z → cong (fst read) (cong (fst CL.pre) (isContr→isProp low z _) ∙ pres1 (snd CL.pre))
            ∙ pres1 (snd read)) (λ z → cong (fst read) (scale 3 z) ∙ kill z)
        module ER = CR.Read read (λ z → cong (fst read) (pre z) ∙ kill z)
          (λ z → cong (fst read) (cong (fst CR.post) (isContr→isProp high z _) ∙ pres1 (snd CR.post))
            ∙ pres1 (snd read))
        module EM = CM.Read idGroupHom
          (λ z → cong (fst CM.pre) (isContr→isProp low z _) ∙ pres1 (snd CM.pre))
          (λ z → cong (fst CM.post) (isContr→isProp high z _) ∙ pres1 (snd CM.post))
        module Shift = Natural.Post (degree (8 + k) 160) a m b
        module Back = Variation.SameLeftClass (degree (8 + k) 160 ∘∙ a) a m b

      abstract
        choose : T.∥ P.Vary b ∥₁
        choose = P.normalize (source-degree (14 + k) 160 b ∙ fixed _ _ tb)
          (commute (14 + k)) S.left S.right

        three : pos 3 ℤ[ G ]· α ≡ A.1g
        three = sym (multiply G S.y 3 2) ∙ multiply G S.y 2 3
          ∙ cong (pos 2 ℤ[ G ]·_) (sym (multiply G (fst S.middle) 3 80) ∙ period _) ∙ rUnitℤ· G _

        nonzero : ¬ (α ≡ A.1g)
        nonzero p = S.live (sym (A.·IdR _) ∙ cong (S.y A.·_) (sym p)
          ∙ sym (multiply G (fst S.middle) 3 80) ∙ period _)

        positive : (c : P.Vary b) → L.value (P.Vary.t c , P.Vary.l c) ≡ A.inv α
        positive c = P.Vary.first c ∙ multiply G _ 2 80
          ∙ cong (fst two) (EL.independent (P.Vary.left c) S.left
            ∙ GroupTheory.invUniqueR G {g = S.y} S.front) ∙ presinv (snd two) S.y

        negative : (c : P.Vary b) → R.value (P.Vary.l c , P.Vary.r c) ≡ A.inv α
        negative c = P.Vary.last c ∙ multiply G _ 2 80
          ∙ cong (fst two) (ER.independent (P.Vary.right c) S.right ∙ S.same
            ∙ GroupTheory.invUniqueR G {g = S.y} S.front) ∙ presinv (snd two) S.y

        middle : (z : M.Candidate) → fst z ≡ α
        middle z = EM.independent z (_ , Back.member fixes _ (snd (Shift.candidate S.middle)))
          ∙ scale 160 _ ∙ multiply G _ 2 80

open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _∸_)
import Cubical.Data.Empty
open import Cubical.HITs.Susp using (suspFun∙)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Range using (suspension-step)
open import HigherStems.SuspendedDegree using (ordinary-degree-class)
open import SeventhSigns using (module At; module First; F; first)
open CubicRowSigns using (module AtSign)
open import ThirdStageRaise using (step)
open import BetaOne as B using (α₁)
open import StemSeven.Cyclic120 using (module Chart)
open import MarkedSeventh using (seventh-stem)
open import VanishingClient using (fourth)
open import SuspensionComposition using (iterate)
import TodaSuspension
open ST using (∣_∣₂)
open IsGroupHom

module Next (k : ℕ) (a : F k) (b : F (3 + k)) (a' : F (suc k)) (b' : F (4 + k))
  (p : ∣ suspFun∙ (fst a) ∣₂ ≡ ∣ a' ∣₂) (q : ∣ suspFun∙ (fst b) ∣₂ ≡ ∣ b' ∣₂)
  (range : ((8 + k) + (9 + k)) ∸ (15 + k) ≡ k + 2)
  (s : At.Signs k a b) where
  open At k a b
  module V = At (suc k) a' b'
  open Signs s
  E = suspension-step (15 + k) (8 + k) k range
  e = fst (fst E)
  private
    t = V.A.inv
    abstract
      preserves : (x y : fst G) → t (e (x A.· y)) ≡ t (e x) V.A.· t (e y)
      preserves x y = cong t (pres· (snd E) x y) ∙ GroupTheory.invDistr V.G _ _
        ∙ π'-comm (15 + k) {A = S₊∙ (10 + k)} _ _

    arrow : GroupHom G V.G
    arrow = (λ x → t (e x)) , makeIsGroupHom preserves
    abstract
      carry : (x y : fst G) → (pos 80 ℤ[ G ]· x) A.· (pos 80 ℤ[ G ]· y) ≡ A.1g →
        (pos 80 ℤ[ V.G ]· t (e x)) V.A.· (pos 80 ℤ[ V.G ]· t (e y)) ≡ V.A.1g
      carry x y xy = cong₂ V.A._·_ (sym (homPresℤ· arrow x (pos 80))) (sym (homPresℤ· arrow y (pos 80)))
        ∙ sym (pres· (snd arrow) _ _) ∙ cong (fst arrow) xy ∙ pres1 (snd arrow)

      nz : (pos 80 ℤ[ V.G ]· t (e (fst middle))) ≡ V.A.1g → Cubical.Data.Empty.⊥
      nz z = live (sym (retEq (fst E) _) ∙ cong (invEq (fst E)) (sym (GroupTheory.invInv V.G _)
        ∙ cong t (homPresℤ· arrow (fst middle) (pos 80) ∙ z)
        ∙ GroupTheory.inv1g V.G ∙ sym (pres1 (snd E))) ∙ retEq (fst E) _)

  private module Up = TodaSuspension.Between
  abstract
    next : V.Signs
    next = record
      { left = _ , Up.member-at l a b V.l a' b' (ordinary-degree-class (8 + k) 3)
          p q _ (snd left)
      ; middle = _ , Up.member-at a m b a' V.m b' p (ordinary-degree-class (11 + k) 3) q _ (snd middle)
      ; right = _ , Up.member-at a b r a' b' V.r p q (ordinary-degree-class (14 + k) 3) _ (snd right)
      ; front = carry (fst middle) (fst left) front
      ; back = carry (fst right) (fst middle) back
      ; live = nz }

    signed : AtSign.α (suc k) a' b' next ≡ V.A.inv (e (AtSign.α k a b s))
    signed = cong (pos 2 ℤ[ V.G ]·_) (sym (homPresℤ· arrow (fst middle) (pos 80)))
      ∙ sym (homPresℤ· arrow y (pos 2))

open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Homotopy.Group.Base using (π'Gr)

module Triple (n m : ℕ) where
  G₀ = π'Gr n (S₊∙ (suc m))
  G₁ = π'Gr (1 + n) (S₊∙ (2 + m))
  G₂ = π'Gr (2 + n) (S₊∙ (3 + m))
  G₃ = π'Gr (3 + n) (S₊∙ (4 + m))
  module A = GroupStr (snd G₁)
  module B₁ = GroupStr (snd G₂)
  module C = GroupStr (snd G₃)
  e = iterate n m 1
  f = iterate (1 + n) (1 + m) 1
  g = iterate (2 + n) (2 + m) 1
  abstract
    signed : (x : fst G₀) (y : fst G₁) (z : fst G₂) (w : fst G₃) →
      y ≡ A.inv (fst e x) → z ≡ B₁.inv (fst f y) → w ≡ C.inv (fst g z) →
      w ≡ C.inv (fst (iterate n m 3) x)
    signed x y z w p q r = r ∙ cong (λ u → C.inv (fst g u)) (q ∙ cong B₁.inv
      (cong (fst f) p ∙ presinv (snd f) (fst e x)) ∙ GroupTheory.invInv G₂ _)

module Follow (s : First.Signs) where
  private
    module N4 = Next 4 (α₁ 8) (α₁ 11) (α₁ 9) (α₁ 12) (step 8) (step 11) refl s
    module N5 = Next 5 (α₁ 9) (α₁ 12) (α₁ 10) (α₁ 13) (step 9) (step 12) refl N4.next
    module N6 = Next 6 (α₁ 10) (α₁ 13) (α₁ 11) (α₁ 14) (step 10) (step 13) refl N5.next
    module N7 = Next 7 (α₁ 11) (α₁ 14) (α₁ 12) (α₁ 15) (step 11) (step 14) refl N6.next
    module N8 = Next 8 (α₁ 12) (α₁ 15) (α₁ 13) (α₁ 16) (step 12) (step 15) refl N7.next
    module N9 = Next 9 (α₁ 13) (α₁ 16) (α₁ 14) (α₁ 17) (step 13) (step 16) refl N8.next
    module N10 = Next 10 (α₁ 14) (α₁ 17) (α₁ 15) (α₁ 18) (step 14) (step 17) refl N9.next
    module N11 = Next 11 (α₁ 15) (α₁ 18) (α₁ 16) (α₁ 19) (step 15) (step 18) refl N10.next
    module N12 = Next 12 (α₁ 16) (α₁ 19) (α₁ 17) (α₁ 20) (step 16) (step 19) refl N11.next
  module Base = AtSign 4 (α₁ 8) (α₁ 11) s
  module Left = AtSign 7 (α₁ 11) (α₁ 14) N6.next
  module LeftExact = Left.Exact (7 , refl) (11 , refl)
    (Chart.period 239 (At.G 7 (α₁ 11) (α₁ 14)) (seventh-stem 7))
    (fourth 10) (fourth 13) (B.three 11) (B.three 14)
  module Middle = AtSign 10 (α₁ 14) (α₁ 17) N9.next
  module MiddleExact = Middle.Exact (10 , refl) (14 , refl)
    (Chart.period 239 (At.G 10 (α₁ 14) (α₁ 17)) (seventh-stem 10))
    (fourth 13) (fourth 16) (B.three 14) (B.three 17)
  module Right = AtSign 13 (α₁ 17) (α₁ 20) N12.next
  module RightExact = Right.Exact (13 , refl) (17 , refl)
    (Chart.period 239 (At.G 13 (α₁ 17) (α₁ 20)) (seventh-stem 13))
    (fourth 16) (fourth 19) (B.three 17) (B.three 20)

  private module T4 = Triple 19 12
  abstract
    link4 : Left.α ≡ T4.C.inv (fst (iterate 19 12 3) Base.α)
    link4 = T4.signed Base.α (AtSign.α 5 (α₁ 9) (α₁ 12) N4.next)
      (AtSign.α 6 (α₁ 10) (α₁ 13) N5.next) Left.α N4.signed N5.signed N6.signed

  private module T7 = Triple 22 15
  abstract
    link7 : Middle.α ≡ T7.C.inv (fst (iterate 22 15 3) Left.α)
    link7 = T7.signed Left.α (AtSign.α 8 (α₁ 12) (α₁ 15) N7.next)
      (AtSign.α 9 (α₁ 13) (α₁ 16) N8.next) Middle.α N7.signed N8.signed N9.signed

  private module T10 = Triple 25 18
  abstract
    link10 : Right.α ≡ T10.C.inv (fst (iterate 25 18 3) Middle.α)
    link10 = T10.signed Middle.α (AtSign.α 11 (α₁ 15) (α₁ 18) N10.next)
      (AtSign.α 12 (α₁ 16) (α₁ 19) N11.next) Right.α N10.signed N11.signed N12.signed
