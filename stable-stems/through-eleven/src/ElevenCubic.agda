{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenCubic where

private
  module ThirdHopfLift where
    -- The third attaching map kills the 3-primary Hopf class even
    -- after composition with an arbitrary self-map of its source.
    open import Cubical.Foundations.Prelude hiding (Lift; lift; lower)
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit; lUnit)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
    open import Cubical.HITs.Susp using (north; south; merid; suspFun)
    import Cubical.HITs.Pushout as P
    import Cubical.HITs.Truncation as Tr
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr')
    open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
    open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import StemSeven.JamesMixedBoundary using (Cone; collapse)
    open import StemSeven.JamesBoundary using (third-attaching)
    open import Cubical.Data.Sigma using (_×_)
    open import HigherStems.ScalarComposition using (source-degree; degree)
    open import ThirdCellTest using (twice)
    open import ThirdAction using (vanishing)
    open import MixedJames using (A; attach)
    import StemSeven.JamesReading as J
    import StemSeven.EtaPre as Pre
    import StableStems.Third
    import BetaOne as B
    open ST using (∣_∣₂)

    α : S₊∙ 14 →∙ S₊∙ 11
    α = suspMap 12 (B.α₁ 5)

    private
      module Act = Pre.With (B.α₁ 5)
      V = π'Gr 10 (S₊∙ 11)
      pre = Act.At.by (S₊∙ 11)

      abstract
        null : ∣ third-attaching ∘∙ α ∣₂ ≡ 1π' 14
        null = cong (fst attach) (B.step 5 ∙ B.α₁-class 6)
          ∙ homPresℤ· attach ∣ StableStems.Third.generator 6 ∣₂ (pos 16)
          ∙ sym twice ∙ cong (pos 2 ℤ[ A ]·_) vanishing ∙ rUnitℤ· A (pos 2)

        with-degree : (g : S₊∙ 11 →∙ S₊∙ 11) → ∣ third-attaching ∘∙ (g ∘∙ α) ∣₂ ≡ 1π' 14
        with-degree g = let (k , e) = πₙ'Sⁿ-gen-by-idfun 10 ∣ g ∣₂ in
          cong (fst attach) (cong (fst pre) e ∙ homPresℤ· pre ∣ idfun∙ _ ∣₂ k
            ∙ cong (k ℤ[ π'Gr 13 (S₊∙ 11) ]·_) (cong ∣_∣₂ (∘∙-idʳ α)))
          ∙ homPresℤ· attach ∣ α ∣₂ k ∙ cong (k ℤ[ A ]·_) null ∙ rUnitℤ· A k

    d = degree 13 3

    inc : typ J.stage → Cone
    inc = P.inr

    -- The coextension, precomposed with a suspended degree three,
    -- can be moved off the top cell by sliding each cone segment.
    Lower : (S₊ 15 → Cone) → Type₀
    Lower y = Σ[ v ∈ (S₊ 15 → typ J.stage) ] y ∘ suspFun (fst d) ≡ inc ∘ v

    private
      t = fst third-attaching

      abstract
        triple : ∣ α ∘∙ d ∣₂ ≡ 1π' 14
        triple = source-degree 13 3 α ∙ cong (pos 3 ℤ[ π'Gr 13 (S₊∙ 11) ]·_) (B.step 5)
          ∙ B.three 6

        slide : {e b : S₊ 11} (q : t e ≡ pt J.stage) (u : e ≡ b) →
          (P.push e ∙ cong inc q) ≡ (P.push b ∙ cong inc (sym (cong t u) ∙ q))
        slide {e} q = J (λ b u → (P.push e ∙ cong inc q)
          ≡ (P.push b ∙ cong inc (sym (cong t u) ∙ q)))
          (cong (λ w → P.push e ∙ cong inc w) (lUnit q))

    Lift : (S₊ 11 → S₊ 11) → Type₀
    Lift a = Σ[ y ∈ (S₊ 15 → Cone) ]
      (collapse ∘ y ≡ suspFun a ∘ suspFun (fst α)) × T.∥ Lower y ∥₁

    private
      module Coextend (g : S₊∙ 11 →∙ S₊∙ 11)
        (p : third-attaching ∘∙ (g ∘∙ α) ≡ const∙ _ _) where
        h = fst g ∘ fst α
        edge : (x : S₊ 14) → Path Cone (P.inr (fst third-attaching (h x))) (P.inr (pt J.stage))
        edge x i = P.inr (fst (p i) x)
        y : S₊ 15 → Cone
        y north = P.inr (fst (p i1) (ptSn 14))
        y south = P.inl tt
        y (merid x i) = (P.push (h x) ∙ edge x) (~ i)

        lower : α ∘∙ d ≡ const∙ _ _ → Lower y
        lower s = v , funExt move
          where
          b = fst g (ptSn 11)
          u : (x : S₊ 14) → h (fst d x) ≡ b
          u x i = fst g (fst (s i) x)
          q : (x : S₊ 14) → t (h (fst d x)) ≡ pt J.stage
          q x i = fst (p i) (fst d x)
          back : (x : S₊ 14) → t b ≡ pt J.stage
          back x = sym (cong t (u x)) ∙ q x

          v : S₊ 15 → typ J.stage
          v north = pt J.stage
          v south = t b
          v (merid x i) = back x (~ i)

          move : (z : S₊ 15) → y (suspFun (fst d) z) ≡ inc (v z)
          move north = refl
          move south = P.push b
          move (merid x i) j = square j (~ i)
            where
            square : PathP (λ k → P.push b k ≡ inc (pt J.stage))
              (P.push (h (fst d x)) ∙ edge (fst d x)) (cong inc (back x))
            square = subst (λ w → PathP (λ k → P.push b k ≡ inc (pt J.stage)) w (cong inc (back x)))
              (sym (slide (q x) (u x))) (symP (compPath-filler' (P.push b) (cong inc (back x))))

        point : Lift (fst g)
        point = y , funExt eq , T.map lower (Iso.fun ST.PathIdTrunc₀Iso triple)
          where
          eq : (z : S₊ 15) → collapse (y z) ≡ suspFun (fst g) (suspFun (fst α) z)
          eq north = refl
          eq south = refl
          eq (merid x i) j = (cong-∙ collapse (P.push (h x)) (edge x)
            ∙ sym (rUnit (sym (merid (h x))))) j (~ i)

    abstract
      lift : (a : S₊ 11 → S₊ 11) → T.∥ Lift a ∥₁
      lift a = T.rec T.squash₁ (λ p → T.map (Coextend.point (a , p))
        (Iso.fun ST.PathIdTrunc₀Iso (with-degree (a , p))))
        (Tr.rec T.squash₁ T.∣_∣₁ (fst (isConnectedSubtr' 10 1
          (isConnectedPath 11 (sphereConnected 11) (a (ptSn 11)) (ptSn 11)))))

-- The third James invariant hits the 3-primary Hopf class on S¹³.
-- No computation of the ambient group π₁₆(S⁵) is assumed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import HigherStems.SuspendedDegree using (ordinary-source-degree)
open import StemSeven.JamesMixedBoundary using (Cone)
import StemSeven.JamesReading as J
import StemSeven.JamesFiniteNull as N
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (suspFun)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr'; isConnected; connectedFunPresConnected; isConnectedFunSubtr)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; bot□)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StableStems.Third using (third-stem)
open import SevenFibreHopf using (module Adj)
open import CubicJamesMap using (X; Z; cubic; realize; η; Reading; top)
private module L = ThirdHopfLift
import StemSeven.EtaPre as Pre
import BetaOne as B
open ST using (∣_∣₂)

A = π'Gr 15 (S₊∙ 5)
D = π'Gr 15 (S₊∙ 13)
private
  module U = Adj (S₊∙ 4) 14
  module V = Adj (S₊∙ 12) 14
  evaluate = π'∘∙Hom 14 cubic
  σ = Pre.With.straight L.α

H : GroupHom A D
H = compGroupHom U.down (compGroupHom evaluate V.up)

target : fst D
target = ∣ B.α₁ 8 ∣₂

Candidate : Type₀
Candidate = Σ[ x ∈ fst A ] fst H x ≡ target

R = π'Gr 14 J.stage
bottom : GroupHom R A
bottom = compGroupHom (π'∘∙Hom 14 J.read-word) U.up

Reduced : Type₀
Reduced = Σ[ c ∈ Candidate ] isInIm bottom (pos 3 ℤ[ A ]· fst c)

private
  abstract
    connected : isConnected 5 (typ J.stage)
    connected = connectedFunPresConnected 5 {f = fst J.read-word}
      (isConnectedPath 5 (sphereConnected 5) _ _)
      (isConnectedFunSubtr 5 7 _ J.M.read-connected)

    shift : ∣ σ ∣₂ ≡ ∣ B.α₁ 7 ∣₂
    shift = cong ∣_∣₂ (Pre.With.to-normal L.α)
      ∙ cong (fst (suspMapπ'Hom {A = S₊∙ 11} 13)) (B.step 5) ∙ B.step 6

    read : fst V.up ∣ η ∘∙ σ ∣₂ ≡ target
    read = sym (cong ∣_∣₂ (bot□ {A = S₊∙ 12} 14 σ))
      ∙ cong (fst (suspMapπ'Hom {A = S₊∙ 12} 14)) shift ∙ B.step 7

    witness : (y : S₊∙ 15 →∙ X) → fst cubic ∘ fst y ≡ fst η ∘ fst σ → Candidate
    witness y q = fst U.up ∣ y ∣₂ ,
      cong (fst V.up) (cong (fst evaluate) (Iso.ret (fst U.adj) ∣ y ∣₂)
        ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) q)) ∙ read

    -- A suspended degree three lowers the coextension by one stage.
    reduce : (z : S₊ 15 → Cone)
      (p : realize (z (ptSn 15)) ≡ pt X) → L.Lower z →
      isInIm bottom (pos 3 ℤ[ A ]· fst U.up ∣ (realize ∘ z , p) ∣₂)
    reduce z p (v , e) = T.map point
      (Tr.rec T.squash₁ T.∣_∣₁ (fst (isConnectedSubtr' 3 1
        (isConnectedPath 4 connected (v (ptSn 15)) (pt J.stage)))))
      where
      y : S₊∙ 15 →∙ X
      y = realize ∘ z , p
      point : (q : v (ptSn 15) ≡ pt J.stage) → Σ[ w ∈ fst R ]
        fst bottom w ≡ pos 3 ℤ[ A ]· fst U.up ∣ y ∣₂
      point q = ∣ (v , q) ∣₂ ,
        cong (fst U.up) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _)
          (sym (cong (realize ∘_) e ∙ cong (λ f → fst f ∘ v) N.read-agrees)))
          ∙ ordinary-source-degree 13 3 y)
        ∙ homPresℤ· U.up ∣ y ∣₂ (pos 3)

    based : (z : S₊ 15 → Cone) →
      fst cubic ∘ realize ∘ z ≡ fst η ∘ fst σ → T.∥ L.Lower z ∥₁ → T.∥ Reduced ∥₁
    based z q t = T.map (λ p → witness (realize ∘ z , p) q , T.rec T.squash₁ (reduce z p) t)
      (Tr.rec T.squash₁ T.∣_∣₁ (fst (isConnectedSubtr' 3 1
        (isConnectedPath 4 (isConnectedPath 5 (sphereConnected 5) _ _) (realize (z (ptSn 15))) (pt X)))))

    from-disk : Reading → T.∥ Reduced ∥₁
    from-disk (r , a , p , q) = T.rec T.squash₁ (λ { (v , e , t) →
      based v (cong (_∘ v) p ∙ cong (r ∘_) e ∙ cong (_∘ suspFun (fst L.α)) q) t })
      (L.lift a)

abstract
  reduced : T.∥ Reduced ∥₁
  reduced = T.rec T.squash₁ from-disk top

  exists : T.∥ Candidate ∥₁
  exists = T.map fst reduced

  hits : isInIm H target
  hits = exists

  nonzero : (x : Candidate) → ¬ (fst x ≡ 1π' 16)
  nonzero (x , e) z = B.nonzero 8 (sym e ∙ cong (fst H) z ∙ IsGroupHom.pres1 (snd H))

  indivisible : (x : Candidate) (y : fst A) → ¬ (pos 3 ℤ[ A ]· y ≡ fst x)
  indivisible (x , e) y p = B.nonzero 8 (sym (snd (inverse 3 8 2 5 refl) D target (B.three 8))
    ∙ cong (pos 2 ℤ[ D ]·_) (cong (pos 8 ℤ[ D ]·_) (sym e ∙ cong (fst H) (sym p)
      ∙ homPresℤ· H y (pos 3)) ∙ sym (multiply D (fst H y) 8 3)
      ∙ Chart.period 23 D (third-stem 8) (fst H y))
    ∙ rUnitℤ· D (pos 2))
