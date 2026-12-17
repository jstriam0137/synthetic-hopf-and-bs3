{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FiveFiltration where

private
  module LastIncidence where
    private
      module TopExponent where
        -- A degree-d relation on a cyclic quotient multiplies the exponent
        -- of the lower image by at most d. Either orientation gives the same bound.
        open import Cubical.Foundations.Prelude
        open import Cubical.Data.Nat using (ℕ; _·_)
        open import Cubical.Data.Int.Base using (ℤ; pos; negsuc; abs)
        open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
        open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
        open import Cubical.Algebra.Group.Properties using (module GroupTheory)
        open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·; ℤ·-negsuc; gen₁-by)
        open import StemSeven.TorsionTransfer using (Comm; module Torsion)
        open import StemThree.TwoPrimaryReadout using (multiply)
        open IsGroupHom

        module At {G Q H : Group₀} (q : GroupHom G Q) (h : GroupHom G H)
          (c : Comm Q) (u : fst Q) (gen : gen₁-by Q u)
          (m : ℕ) (low : (x : fst G) → isInKer q x → pos m ℤ[ H ]· fst h x ≡ GroupStr.1g (snd H)) where
          private
            module A = GroupStr (snd G)
            module B = GroupStr (snd Q)
            module C = GroupStr (snd H)

            abstract
              same : (v w : fst G) → fst q v ≡ fst q w → isInKer h w →
                pos m ℤ[ H ]· fst h v ≡ C.1g
              same v w eq e = cong (pos m ℤ[ H ]·_)
                (sym (pres· (snd h) v (A.inv w) ∙ cong (fst h v C.·_)
                  (presinv (snd h) w ∙ cong C.inv e ∙ GroupTheory.inv1g H) ∙ C.·IdR _))
                ∙ low _ (pres· (snd q) v (A.inv w)
                  ∙ cong₂ B._·_ eq (presinv (snd q) w) ∙ B.·InvR _)

              positive : (d : ℕ) (y : fst G) → fst q y ≡ pos d ℤ[ Q ]· u → isInKer h y →
                (x : fst G) → pos (m · d) ℤ[ H ]· fst h x ≡ C.1g
              positive d y r z x = finish (gen (fst q x))
                where
                finish : Σ[ k ∈ ℤ ] fst q x ≡ k ℤ[ Q ]· u → pos (m · d) ℤ[ H ]· fst h x ≡ C.1g
                finish (k , s) = multiply H (fst h x) m d
                  ∙ cong (pos m ℤ[ H ]·_) (sym (homPresℤ· h x (pos d)))
                  ∙ same (pos d ℤ[ G ]· x) (k ℤ[ G ]· y)
                    (homPresℤ· q x (pos d) ∙ cong (pos d ℤ[ Q ]·_) s
                      ∙ homPresℤ· (Torsion.scale Q c d) u k
                      ∙ cong (k ℤ[ Q ]·_) (sym r) ∙ sym (homPresℤ· q y k))
                    (homPresℤ· h y k ∙ cong (k ℤ[ H ]·_) z ∙ rUnitℤ· H k)

          abstract
            bound : (d : ℤ) (y : fst G) → fst q y ≡ d ℤ[ Q ]· u → isInKer h y →
              (x : fst G) → pos (m · abs d) ℤ[ H ]· fst h x ≡ C.1g
            bound (pos n) y = positive n y
            bound (negsuc n) y r z = positive _ (A.inv y)
              (presinv (snd q) y ∙ cong B.inv (r ∙ ℤ·-negsuc Q n u) ∙ GroupTheory.invInv Q _)
              (presinv (snd h) y ∙ cong C.inv z ∙ GroupTheory.inv1g H)

    -- For a readout on the thirteen-skeleton respecting one more
    -- attaching relation, an exponent on the twelve-skeleton suffices.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Data.Nat using (ℕ; _·_)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
    import Cubical.HITs.Truncation as Tr
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; π'∘∙Hom; 1π')
    open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import StemSeven.ProjectiveExtension using (L; module Sphere)
    open import StemSeven.SphereAction using (module Read)
    open import StemSeven.CellCollapse using (collapse)
    open import StemSeven.CircleExponents using (Exponent)
    open import CellObstruction using (Degree; Null)
    import SuspendedClasses
    import CellExponent

    private
      H = π'Gr 13 (S₊∙ 3)
      open IsGroupHom

    module On {X : Pointed₀} (a : S₊ 12 → typ X) (c : isConnected 8 (typ X))
      (m : ℕ) (e : Exponent m (π'Gr 12 X)) where
      module C = CellExponent.At {X} 5 a c
      open C using (Y; q)
      G = π'Gr 12 Y
      Q = π'Gr 12 (S₊∙ 13)
      top = π'∘∙Hom 12 q

      private
        abstract
          kernel : (x : fst G) → isInKer top x → pos m ℤ[ G ]· x ≡ 1π' 13
          kernel x t = Tr.rec (ST.squash₂ _ _) (λ p → T.rec (ST.squash₂ _ _) (λ { (v , r) →
            let i = C.Thirteen.inc p
            in cong (pos m ℤ[ G ]·_) (sym r) ∙ sym (homPresℤ· i v (pos m))
              ∙ cong (fst i) (e v) ∙ pres1 (snd i) }) (C.Thirteen.kernel p x t))
            (fst (isConnectedPath 1 (isConnectedSubtr 2 6 c) (a (ptSn 12)) (pt X)))

          constant : (v : S₊ 13 → L) → Null v → Sphere.value 12 v ≡ 1π' 14
          constant v = T.rec (ST.squash₂ _ _) λ { (z , p) →
            cong (Sphere.value 12) p
            ∙ Read.Along.natural 12 (S₊∙ 13) (λ _ → z) (const∙ _ _)
            ∙ pres1 (snd (Read.Along.read 12 (S₊∙ 13) (λ _ → z))) }

        module For (h : typ Y → L) where
          r = Read.Along.read 12 Y h

          abstract
            low : (x : fst G) → isInKer top x → pos m ℤ[ H ]· fst r x ≡ 1π' 14
            low x t = sym (homPresℤ· r x (pos m)) ∙ cong (fst r) (kernel x t) ∙ pres1 (snd r)

          module M = TopExponent.At top r (π'-comm 11 {A = S₊∙ 13})
            ST.∣ idfun∙ (S₊∙ 13) ∣₂ (πₙ'Sⁿ-gen-by-idfun 12) m low

          abstract
            hit : (y : S₊ 13 → typ Y) (p : collapse (y (ptSn 13)) ≡ ptSn 13) (d : ℕ) →
              Degree 12 (collapse ∘ y , p) d → Null (h ∘ y) →
              (x : fst G) → pos (m · d) ℤ[ H ]· fst r x ≡ 1π' 14
            hit y p d (k , s , w) z x = Tr.rec (ST.squash₂ _ _) (λ t →
              subst (λ n → pos (m · n) ℤ[ H ]· fst r x ≡ 1π' 14) s
                (M.bound k ST.∣ y , t ∣₂
                  (SuspendedClasses.pointed (isConnectedSubtr 3 11 (sphereConnected 13))
                    (q ∘∙ (y , t)) (collapse ∘ y , p) refl ∙ w)
                  (sym (Read.Along.natural 12 Y h (y , t)) ∙ constant (h ∘ y) z) x))
              (fst (isConnectedPath 1 (isConnectedSubtr 2 6 C.next) (y (ptSn 13)) (pt Y)))

      abstract
        bound : (h : typ Y → L) (y : S₊ 13 → typ Y) (p : collapse (y (ptSn 13)) ≡ ptSn 13) (d : ℕ) →
          Degree 12 (collapse ∘ y , p) d → Null (h ∘ y) →
          (v : S₊ 13 → typ Y) → pos (m · d) ℤ[ H ]· Sphere.value 12 (h ∘ v) ≡ 1π' 14
        bound h y p d s z v = Tr.rec (ST.squash₂ _ _) (λ t →
          cong (pos (m · d) ℤ[ H ]·_) (Read.Along.natural 12 Y h (v , t))
          ∙ For.hit h y p d s z ST.∣ v , t ∣₂)
          (fst (isConnectedPath 1 (isConnectedSubtr 2 6 C.next) (v (ptSn 13)) (pt Y)))

-- Collapse the eight-skeleton before using the last three cells.
-- This retains the degree-five pair but leaves no five-torsion in
-- its thirteenth homotopy group.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.ProjectiveExtension using (L; power; module Sphere)
open import StemSeven.SphereAction using (scale)
open import StemSeven.CellCollapse using (collapse)
open import StemSeven.CircleExponents using (Exponent)
open import StemSeven.EnhancedChain using (Enhanced)
open import SevenIncidence using (Long)
open import CellPowers using (Period)
open import CellObstruction using (Null)
import TwoCellFactor
import CircleReach
import SevenReflection
import CellExponent
import SuspendedClasses

private
  H = π'Gr 13 (S₊∙ 3)

module On (s : Long) where
  open Long s
  open Enhanced e using (a₇; a₈; a₉; a₁₀)
  open SevenReflection.On s using (X₁₃; to-R; project; covers)
  module B = TwoCellFactor.On a₈ a₉
  module U₁₀ = CellExponent.At {S₊∙ 9} 2 B.g (isConnectedSubtr 8 2 (sphereConnected 9))
  module M₁₁ = TwoCellFactor.Along a₁₀ B.m₁₀
  module U₁₁ = CellExponent.At {U₁₀.Y} 3 (B.m₁₀ ∘ a₁₀) U₁₀.next
  module M₁₂ = TwoCellFactor.Along a₁₁ M₁₁.map
  module U₁₂ = CellExponent.At {U₁₁.Y} 4 (M₁₁.map ∘ a₁₁) U₁₁.next
  module M₁₃ = TwoCellFactor.Along a₁₂ M₁₂.map
  a = M₁₂.map ∘ a₁₂
  Y = P.cofib a
  y : S₊ 13 → Y
  y = M₁₃.map ∘ a₁₃

  private
    top : (x : X₁₃) → collapse (M₁₃.map x) ≡ collapse x
    top (P.inl _) = refl
    top (P.inr x) = refl
    top (P.push z i) = refl

  module At (d : ℕ) (kill : Period d (P.cofib a₇))
    (ten : Exponent 24 (π'Gr 12 U₁₀.Y))
    (eleven : Exponent 2 (π'Gr 12 (S₊∙ 11))) (twelve : Exponent 2 (π'Gr 12 (S₊∙ 12))) where
    u : X₁₃ → L
    u = power d ∘ project
    module Last = LastIncidence.On {U₁₂.Y} a U₁₂.next 96
      (U₁₂.exponent 48 2 (U₁₁.exponent 24 2 ten eleven) twelve)

    private
      abstract
        factor : T.∥ Σ[ h ∈ (Y → L) ] u ≡ h ∘ M₁₃.map ∥₁
        factor = M₁₃.factor u (M₁₂.factor _ (M₁₁.factor _ (B.factor _
          (kill (λ z → project (P.inr (P.inr (P.inr (P.inr (P.inr z))))))))))

        relation : (h : Y → L) → u ≡ h ∘ M₁₃.map → Null (h ∘ y)
        relation h eq = T.∣ power d (fst (read (P.inr (P.inl tt)))) ,
          funExt (λ z → sym (funExt⁻ eq (a₁₃ z)) ∙ sym
            (cong (λ w → power d (fst (read (P.inr w)))) (P.push z))) ∣₁

        spherical : (v : S₊ 13 → X₁₃) → pos 672 ℤ[ H ]· Sphere.value 12 (u ∘ v) ≡ 1π' 14
        spherical v = T.rec2 (ST.squash₂ _ _) (λ { (h , w) (p , k , l , r) →
          let q = top (a₁₃ (ptSn 13)) ∙ p
          in cong (λ f → pos 672 ℤ[ H ]· Sphere.value 12 (f ∘ v)) w
            ∙ Last.bound h y q 7 (k , l , SuspendedClasses.pointed
              (isConnectedSubtr 3 11 (sphereConnected 13))
              (collapse ∘ y , q) (collapse ∘ a₁₃ , p) (funExt (top ∘ a₁₃)) ∙ r)
              (relation h w) (M₁₃.map ∘ v) }) factor pointed

    abstract
      bound : (x : fst H) → pos 672 ℤ[ H ]· (pos d ℤ[ H ]· x) ≡ 1π' 14
      bound x = T.rec (ST.squash₂ _ _) (λ { (v , p) →
        cong (pos 672 ℤ[ H ]·_) (cong (pos d ℤ[ H ]·_) (sym p)
          ∙ sym (scale 12 d (project ∘ v))) ∙ spherical v })
        (CircleReach.From.reach 10 to-R covers x)
