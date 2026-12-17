{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdSphereLower where

private
  module CircleProduct where
    -- The two-cell test detects composites from S³ whenever the
    -- corresponding class into S¹¹ is not divisible by three.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
    open import Cubical.HITs.Susp using (north; south; merid; suspFun∙)
    open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
    open import StemSeven.TorsionTransfer using (two)
    open import StemSeven.CellCollapse using (collapse)
    open import StemSeven.ProjectiveExtension using (L)
    open import CellObstruction using (Period; Null; free; pointed)
    open import SevenIncidence using (Long; stages)
    open import TripleSphereFibre using (X; Y; module F)
    open import FiveBoundary using (v; obstruction)
    open import SuspendedClasses using (up∙; module Right)
    import CircleCellTest
    import FiveBottom
    import SevenReflection

    private
      module Twice (a : S₊∙ 11 →∙ S₊∙ 4) (p : Period 3 4 Y) where
        g = suspFun∙ (fst a)
        pre = Right.pre a Y
        G = π'Gr 4 Y
        H = π'Gr 11 Y
        U = π'Gr 4 (S₊∙ 5)
        w : fst H
        w = ∣ v ∘∙ g ∣₂
        abstract
          three : pos 3 ℤ[ H ]· w ≡ 1π' 12
          three = sym (homPresℤ· pre ∣ v ∣₂ (pos 3))
            ∙ cong (fst pre) (p _) ∙ IsGroupHom.pres1 (snd pre)

          reflect : (d : S₊∙ 5 →∙ S₊∙ 5) →
            ∣ d ∣₂ ≡ pos 2 ℤ[ U ]· ∣ id∙ (S₊∙ 5) ∣₂ →
            Null (fst v ∘ fst d ∘ fst g) → Null (fst v ∘ fst g)
          reflect d e z = free (v ∘∙ g) (sym (snd (two 1) H w three)
            ∙ cong (pos 2 ℤ[ H ]·_) (sym (homPresℤ· pre ∣ v ∣₂ (pos 2))
              ∙ cong (fst pre) (sym (cong (pos 2 ℤ[ G ]·_) (cong ∣_∣₂ (∘∙-idˡ v)))
                ∙ sym (homPresℤ· (π'∘∙Hom 4 v) ∣ id∙ _ ∣₂ (pos 2))
                ∙ cong (fst (π'∘∙Hom 4 v)) (sym e)) ∙ pointed ((v ∘∙ d) ∘∙ g) z)
            ∙ rUnitℤ· H (pos 2))

      module Product (h : S₊ 5 → L) (g : S₊∙ 12 →∙ S₊∙ 5) where
        adj : S₊∙ 6 →∙ S₊∙ 3
        fst adj north = north
        fst adj south = north
        fst adj (merid u i) = h u i
        snd adj = refl

        abstract
          reflects : ∣ adj ∘∙ suspFun∙ (fst g) ∣₂ ≡ 1π' 13 → Null (h ∘ fst g)
          reflects z = T.map (λ { (v , e) → h (fst g (ptSn 12)) , funExt λ x →
            subst (λ u → cong u (merid x) ≡ cong u (merid (ptSn 12))) (sym e) refl })
            (free (adj ∘∙ suspFun∙ (fst g)) z)

    module With (p₄ : Period 3 4 Y) (p₅ : Period 1 5 Y) (p₆ : Period 1 6 Y)
        (q₈ : Period 9 8 X) (p₈ : Period 9 8 Y)
        (p₉ : Period 1 9 Y) (p₁₀ : Period 1 10 Y) (q₁₂ : Period 9 12 X)
        (a : S₊∙ 11 →∙ S₊∙ 4) where
      private
        g = suspFun∙ (fst a)
        module At (c : Long) where
          module B = FiveBottom.On (Long.e c)
          module R = SevenReflection.On c
          open CircleCellTest.On c
          module W = CircleCellTest.On.With c X p₄ p₅ p₆ q₈ p₈ p₉ p₁₀ q₁₂

          module Bottom (b : S₊∙ 5 →∙ B.Y) (deg : ∣ B.project ∘∙ b ∣₂ ≡
              pos 2 ℤ[ π'Gr 4 (S₊∙ 5) ]· ∣ id∙ (S₊∙ 5) ∣₂) where
            u = include ∘ fst b
            module P = Product (R.project ∘ u) g
            abstract
              factor : ∣ P.adj ∘∙ suspFun∙ (fst g) ∣₂ ≡ 1π' 13 → isInIm (F.A→B 17) ∣ up∙ 6 g ∣₂
              factor e = obstruction g (Twice.reflect a p₄ (B.project ∘∙ b) deg
                (T.map2 (λ { (k , s) (y , eq) → k y , funExt λ z →
                  sym (s (fst b (fst g z))) ∙ cong k (funExt⁻ eq z) })
                  (W.extend v) (R.reflect (u ∘ fst g) (P.reflects e))))

      abstract
        detects : ¬ isInIm (F.A→B 17) ∣ up∙ 6 g ∣₂ →
          T.∥ Σ[ h ∈ (S₊∙ 6 →∙ S₊∙ 3) ] ¬ (∣ h ∘∙ suspFun∙ (fst g) ∣₂ ≡ 1π' 13) ∥₁
        detects nz = T.rec T.squash₁ (λ c → T.map
          (λ { (b , d) → At.Bottom.P.adj c b d , λ e → nz (At.Bottom.factor c b d e) })
          (FiveBottom.On.based (Long.e c))) stages

-- For every element of order three in π₁₀(S³), a composite with its
-- third suspension has order exactly three in π₁₃(S³).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Int.Base using (pos)
import Cubical.Data.Empty
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Range using (module Stem)
open import StemSeven.FromThree using (S)
open import StemSeven.SixKernel using (E)
open import StemSeven.TorsionTransfer using (inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.PrimaryAssembly using (α₃; α₃-period; α₃-nonzero)
open import StemThree.TwoPrimaryReadout using (multiply)
open import MarkedSeventh using (seventh-stem)
open import UnstableClient using (six-injective)
open import TripleSphereFibre using (module F)
open import TripleSphereAction using (post)
open import TripleSphereRealization using (Y₄; Y₅; Y₆; Y₈; Y₉; Y₁₀; X₈; X₁₂)
import LiteralRise

module R = LiteralRise.From 9 (S₊∙ 3)
A = π'Gr 12 (S₊∙ 3)
Product : (S₊∙ 6 →∙ S₊∙ 3) → fst S → fst A
Product a g = fst (π'∘∙Hom 12 a) (fst (R.rise 3) g)

private
  open IsGroupHom
  module D = Stem 7
  module C = Chart 239 (D.G 2) (seventh-stem 2)
  u = D.stabilize 2
  hom = GroupEquiv→GroupHom u
  module At (g : fst S) (p : pos 3 ℤ[ S ]· g ≡ 1π' 10) (nz : ¬ (g ≡ 1π' 10)) where
    abstract
      survives : ¬ isInIm (F.A→B 17) (fst (R.rise 8) g)
      survives = T.rec (Cubical.Data.Empty.isProp⊥) λ { (x , q) →
        nz (sym (snd (inverse 3 80 2 53 refl) S g p)
          ∙ cong (pos 2 ℤ[ S ]·_) (six-injective _ (sym (retEq (fst u) _)
            ∙ cong (invEq (fst u)) (homPresℤ· (compGroupHom E hom) g (pos 80)
              ∙ cong (pos 80 ℤ[ D.G 2 ]·_) (sym q ∙ post 7 2 x)
              ∙ sym (multiply (D.G 2) x 80 3) ∙ C.period x ∙ sym (pres1 (snd hom)))
            ∙ retEq (fst u) _))
          ∙ rUnitℤ· S (pos 2)) }

    Nonzero = T.∥ Σ[ a ∈ (S₊∙ 6 →∙ S₊∙ 3) ] ¬ (Product a g ≡ 1π' 13) ∥₁
    abstract
      using-representative : (f : S₊∙ 10 →∙ S₊∙ 3) → ∣ f ∣₂ ≡ g → Nonzero
      using-representative f e = T.map (λ { (a , z) → a , λ q →
        z (cong (fst (π'∘∙Hom 12 a)) (R.compare 3 f ∙ cong (fst (R.rise 3)) e) ∙ q) })
        (CircleProduct.With.detects Y₄ Y₅ Y₆ X₈ Y₈ Y₉ Y₁₀ X₁₂ (R.literal 1 f)
          (λ q → survives (subst (isInIm (F.A→B 17))
            (R.compare 8 f ∙ cong (fst (R.rise 8)) e) q)))

abstract
  detects : (g : fst S) → pos 3 ℤ[ S ]· g ≡ 1π' 10 → ¬ (g ≡ 1π' 10) →
    T.∥ Σ[ a ∈ (S₊∙ 6 →∙ S₊∙ 3) ] ¬ (Product a g ≡ 1π' 13) ∥₁
  detects g p nz = T.rec T.squash₁ (λ { (f , e) → At.using-representative g p nz f e })
    (ST.elim {B = λ x → T.∥ Σ[ f ∈ (S₊∙ 10 →∙ S₊∙ 3) ] ∣ f ∣₂ ≡ x ∥₁}
      (λ _ → isProp→isSet T.squash₁) (λ f → T.∣ f , refl ∣₁) g)

  marked : T.∥ Σ[ a ∈ (S₊∙ 6 →∙ S₊∙ 3) ] ¬ (Product a α₃ ≡ 1π' 13) ∥₁
  marked = detects α₃ α₃-period α₃-nonzero

  period : (a : S₊∙ 6 →∙ S₊∙ 3) → pos 3 ℤ[ A ]· Product a α₃ ≡ 1π' 13
  period a = sym (homPresℤ· f α₃ (pos 3)) ∙ cong (fst f) α₃-period ∙ pres1 (snd f)
    where
    f : Cubical.Algebra.Group.Morphisms.GroupHom S A
    f = compGroupHom (R.rise 3) (π'∘∙Hom 12 a)

  order-three : T.∥ Σ[ x ∈ fst A ] (pos 3 ℤ[ A ]· x ≡ 1π' 13) × (¬ (x ≡ 1π' 13)) ∥₁
  order-three = T.map (λ { (a , nz) → Product a α₃ , period a , nz }) marked
